import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16175194287) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 3424613) (lf 15235113123) (lf 15235113123)) (node (lf 68723570810925) (lf 138553766936676) (lf 68723570810925) (lf 68723570810925)) (lf 999917328870719638)) (node (node (lf 1695889) (lf 1024059) (lf 1695889) (lf 1695889)) (node (lf 10920724719606218129416) (lf 14362386518) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 17248493745) (lf 139103322218701)) (node (node (lf 47832447049751) (lf 3293443) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 14227767313) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 141302345474265)) (node (node (lf 4093878299) (lf 3326257) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (lf 62127843434569) (lf 136904835915945))) (node (node (node (lf 73733) (lf 62129856716849) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 3408241) (lf 125905424130211) (lf 125905424130211)) (lf 16980091053) (lf 1794139)) (node (node (lf 1712273) (lf 140754468700348) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 17046741118) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 7896026205551422750854) (lf 3293453) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 16912449553) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 14832607389) (lf 3309885) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 126456320278586) (lf 31339638497305) (lf 31339638497305)) (lf 14430150867) (lf 16040878283))) (node (node (node (lf 1630343) (lf 141303419347177) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 3391869) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 990912328639266970)) (node (node (lf 29138736029715) (lf 140754602934462) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 14227767303) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926090784102505085681668) (lf 140202833862815)) (node (node (lf 119309428007063) (lf 3211543) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661720085) (lf 136349643374616) (lf 33538661720085) (lf 33538661720085)) (lf 100344827939109294114947140) (lf 130307766132901)) (node (node (lf 14966579355) (lf 3490121) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 119860995244116) (lf 16711622837) (lf 16711622837)) (lf 121510599237843) (lf 68726792429613))) (node (node (node (lf 1679505) (lf 3080313) (lf 1679505) (lf 1679505)) (node (lf 100617059360931) (lf 1187973) (lf 100617059360931) (lf 100617059360931)) (lf 12819341489) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 17249050873) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 16912449543) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571364) (lf 139649252048936) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731143) (lf 128108608643239)) (node (node (lf 10805813401) (lf 3490135) (lf 10805813401) (lf 10805813401)) (node (lf 103916399648939) (lf 123159932829786) (lf 103916399648939) (lf 103916399648939)) (lf 188022797295638) (lf 139104396091565)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3359079) (lf 55528088969251) (lf 55528088969251)) (node (lf 12685107381) (lf 138553901154406) (lf 12685107381) (lf 12685107381)) (lf 136904298930391)) (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 101716705222823) (lf 15033475168) (lf 101716705222823) (lf 101716705222823)) (lf 1153025970829459632) (lf 9298167940976811344076)) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 14630469649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477224663142154308) (lf 123709622460577)) (node (node (lf 4093878293) (lf 3473717) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552530086) (lf 125356540198966) (lf 855785096552530086) (lf 855785096552530086)) (lf 62128917192781) (lf 136905372803241))) (node (node (node (lf 1122437) (lf 13577312605488510795824) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 3506545) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 122610379350219)) (node (node (lf 1234000593027235859) (lf 2089087) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1400875) (lf 10200743943) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 52232909938767)) (node (node (lf 18143619768329) (lf 3244303) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 92369177608216) (lf 12282405043) (lf 12282405043)) (lf 13893198019) (lf 1876069)) (node (node (lf 4228128799) (lf 3490115) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 139650460008506) (lf 12416639157) (lf 12416639157)) (lf 14698602707) (lf 130857723248842))) (node (node (node (lf 79791760533807327459983364) (lf 132506789224625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 3506557) (lf 56628003266595) (lf 56628003266595)) (lf 17114325175) (lf 53332555817037)) (node (node (lf 29139004497941) (lf 141304359002361) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 14630469639) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 119309428007061) (lf 3424537) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674136010772) (lf 100066832859176) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15906480331) (lf 1062977070778040484)) (node (node (lf 8191210140627843104918) (lf 3457357) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 131955623329876) (lf 12416524441) (lf 12416524441)) (lf 121510599237829) (lf 16980517101))) (node (node (node (lf 1417373) (lf 25233924152) (lf 1417373) (lf 1417373)) (node (lf 6715398561535624495238) (lf 11275378728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12819308705) (lf 123709890978005)) (node (node (lf 117110136348821) (lf 141303956250849) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 10200743953) (lf 3288719399) (lf 3288719399)) (lf 98530627489893313900199942) (lf 12986944728738600452128)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 116560312827956) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966989007) (lf 131407143526599)) (node (node (lf 8264866511433774596240) (lf 3244381) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (lf 119311441748119) (lf 1957999)))) (node (node (node (node (lf 1204359) (lf 16040911023) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3506535) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 139654083887216) (lf 103916399665325) (lf 103916399665325)) (lf 123709622493337)) (node (node (lf 1187857) (lf 68726792364093) (lf 1187857) (lf 1187857)) (node (lf 128104447402121) (lf 15436128358) (lf 128104447402121) (lf 128104447402121)) (lf 1153024871049330848) (lf 9298154428528259072156)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 15301640209) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1477224663142154248) (lf 9445746397716005126304)) (node (node (lf 10537361557) (lf 3408183) (lf 10537361557) (lf 10537361557)) (node (lf 855784546461073558) (lf 138550679928886) (lf 855784546461073558) (lf 855784546461073558)) (lf 132505178595533) (lf 1117024664621465768))) (node (node (node (lf 1105927) (lf 141303419363565) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 3424633) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 121510733373595)) (node (node (lf 14161191059) (lf 69826438225983) (lf 14161191059) (lf 14161191059)) (node (lf 11745468587) (lf 12080021511) (lf 11745468587) (lf 11745468587)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 10330428896601853558792) (lf 3358995) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550856883) (lf 10201137176) (lf 12550856883) (lf 12550856883)) (lf 1679437) (lf 195719848296484)) (node (node (lf 6375596055) (lf 3342661) (lf 6375596055) (lf 6375596055)) (node (lf 12416639145) (lf 15033172040) (lf 12416639145) (lf 12416639145)) (lf 14698569875) (lf 130857051963562))) (node (node (node (lf 237585) (lf 9445818464107209818288) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 3473791) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 68725718605909)) (node (node (lf 83417800140907063963435012) (lf 141304358969585) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 15301640199) (lf 11879686315) (lf 11879686315)) (lf 1026932878448541828) (lf 9371954918371161194702)) (node (node (lf 7969822190145161576596) (lf 3195163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 117659019165736) (lf 101716973740181) (lf 101716973740181)) (lf 14832738501) (lf 1892455)) (node (node (lf 53328528777241) (lf 3424597) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150418326558640242840) (lf 119861129461846) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 990910679573217476) (lf 15906676941))) (node (node (node (lf 253969) (lf 136904835801273) (lf 253969) (lf 253969)) (node (lf 26940786663461) (lf 12214902838) (lf 26940786663461) (lf 26940786663461)) (lf 17248542881) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 9482770506747171700960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 12080021521) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 123710025212121)) (node (node (lf 120407194820755) (lf 3424553) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149973103861798) (lf 125356405981236) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 16040714443) (lf 8781695141208057757862)) (node (node (lf 11208532131) (lf 3375457) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221082) (lf 126458870415456) (lf 855787295844221082) (lf 855787295844221082)) (lf 122609976631495) (lf 69826572574799)))) (node (node (node (node (lf 1597587) (lf 140203773452463) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3285391) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 1008925627905638552)) (node (node (lf 663569) (lf 141304224522429) (lf 663569) (lf 663569)) (node (lf 128104447385737) (lf 16644087928) (lf 128104447385737) (lf 128104447385737)) (lf 13356277955) (lf 53332690034767)) (node (node (lf 118209782210711) (lf 3178765) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702697) (lf 16107044881) (lf 11879702697) (lf 11879702697)) (lf 1486237360290619458) (lf 1876195)) (node (node (lf 12684894365) (lf 3522871) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136309) (lf 117660227125306) (lf 66524279136309) (lf 66524279136309)) (lf 1080978823360118928) (lf 16040960171))) (node (node (node (lf 581639) (lf 132507192074449) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 3539321) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732412989545260630046) (lf 120410684874907)) (node (node (lf 12013756563) (lf 141304358756543) (lf 12013756563) (lf 12013756563)) (node (lf 102816082649251) (lf 12482723847) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 123710025162959)) (node (node (lf 101715094462613) (lf 3178773) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 123155503644696) (lf 12550824083) (lf 12550824083)) (lf 7315529805) (lf 128108474425541)) (node (node (lf 12819112095) (lf 3375433) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297257) (lf 16643981384) (lf 136901614297257) (lf 136901614297257)) (lf 186923151433796) (lf 62129722662957))) (node (node (node (lf 630829) (lf 1859763) (lf 630829) (lf 630829)) (node (lf 127004935774371) (lf 1106053) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 53332555767837)) (node (node (lf 99516071190675) (lf 17249067249) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 16107044871) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3277089) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 126455112319016) (lf 103916265447589) (lf 103916265447589)) (lf 1695823) (lf 196819494158374)) (node (node (lf 123705863954589) (lf 3359063) (lf 123705863954589) (lf 123705863954589)) (node (lf 11584834534455803985946) (lf 131955757547606) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990910679573102740) (lf 139104396091621))) (node (node (node (lf 647215) (lf 136904768684216) (lf 647215) (lf 647215)) (node (lf 10920724719606218145828) (lf 1089608) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12685025441) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 12482723857) (lf 12819243183) (lf 12819243183)) (lf 1035941177349128326) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3309867) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1396149973036613654) (lf 138550545711156) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 8781650092566125297862) (lf 136904835916005)) (node (node (lf 11476983971) (lf 3490145) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (lf 999917878962176198) (lf 13503584176538181550126))))) (node (node (node (node (node (lf 286739) (lf 140203907735783) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 3457381) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810909) (lf 139653278580836) (lf 68723570810909) (lf 68723570810909)) (lf 123709622509781)) (node (node (lf 1302663) (lf 1040475) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 14630469637) (lf 97318121824421) (lf 97318121824421)) (lf 17248493729) (lf 139103322218653)) (node (node (lf 84022336846697872777953286) (lf 3326211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 14228267092) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 123709890961569)) (node (node (lf 2214830101) (lf 3375413) (lf 2214830101) (lf 2214830101)) (node (lf 105015642841239) (lf 117659958689846) (lf 105015642841239) (lf 105015642841239)) (lf 62128917192783) (lf 136905372803301))) (node (node (node (lf 172037) (lf 62129722499121) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 3441009) (lf 99517413499043) (lf 99517413499043)) (lf 16980091037) (lf 6376104027)) (node (node (lf 1204243) (lf 1153060608667254972) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 1187847) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 53332690001951)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 16174686381) (lf 16912621692) (lf 16174686381) (lf 16174686381)) (lf 13758980291) (lf 15504007331)) (node (node (lf 8117414157133615939732) (lf 3277119) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 131953878499386) (lf 66524279119913) (lf 66524279119913)) (lf 14698586323) (lf 16040878251))) (node (node (node (lf 1122313) (lf 132507057856689) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 3416479) (lf 30239724216359) (lf 30239724216359)) (lf 17114325179) (lf 999919527894007962)) (node (node (lf 46730922074131) (lf 1153061708313116862) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 14228185172) (lf 1417261) (lf 1417261)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 88520954912905) (lf 3227927) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387141674337476644) (lf 138548666662936) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027432139) (lf 128108474179749)) (node (node (lf 12819095703) (lf 3539273) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (lf 119311307530437) (lf 13429788193594314162220))) (node (node (node (lf 1286277) (lf 25233924152) (lf 1286277) (lf 1286277)) (node (lf 127005338427555) (lf 10200743941) (lf 127005338427555) (lf 127005338427555)) (lf 12819341473) (lf 105180088500219139439820828)) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 16912539772) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 53332689952801)) (node (node (lf 10404369013426501156891) (lf 3227941) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 846777897163571348) (lf 100067638165556) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449862223) (lf 131407277777095)) (node (node (lf 123705863938201) (lf 3539287) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (lf 188022327394326) (lf 139104127590605)))) (node (node (node (node (lf 1204357) (lf 140203907735727) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3408231) (lf 29140078338083) (lf 29140078338083)) (node (lf 12685107373) (lf 139653412798566) (lf 12685107373) (lf 12685107373)) (lf 123709622509721)) (node (node (lf 1695903) (lf 8389501021) (lf 1695903) (lf 1695903)) (node (lf 97318121824393) (lf 15301640197) (lf 97318121824393) (lf 97318121824393)) (lf 1153025970829459616) (lf 8265136760400524181660)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 12101424440460528091144) (lf 9445746397716005191888)) (node (node (lf 6241361941) (lf 3506485) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530070) (lf 126456051843126) (lf 855785096552530070) (lf 855785096552530070)) (lf 62128917192777) (lf 1117024664621465828))) (node (node (node (lf 1220741) (lf 1657386792661942320) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 3252619) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 122610379350171)) (node (node (lf 10134659219) (lf 8523735135) (lf 10134659219) (lf 10134659219)) (node (lf 1342104577880981547) (lf 10201653272) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8338874188302428700867) (lf 69825364451415)) (node (node (lf 18143619751945) (lf 3260687) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 98966247473176) (lf 12550840499) (lf 12550840499)) (lf 14698537163) (lf 59930162274341)) (node (node (lf 6375612447) (lf 3178821) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974313) (lf 14227767368) (lf 101717107974313) (lf 101717107974313)) (lf 14430134467) (lf 130857723248810))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464107210014928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 3359103) (lf 56628540137507) (lf 56628540137507)) (lf 17114325167) (lf 68725987057755)) (node (node (lf 46731190542357) (lf 141304359002353) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 14630838362) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 119307817394313) (lf 3490073) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363464596172608667668) (lf 102265856147496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 1044961022799544484)) (node (node (lf 1318945) (lf 3342673) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 136353669906516) (lf 16711622825) (lf 16711622825)) (lf 121510599237781) (lf 16175177933))) (node (node (node (lf 1679517) (lf 141303956185305) (lf 1679517) (lf 1679517)) (node (lf 8486285992611741450374) (lf 12080021509) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248542905) (lf 123709890977997)) (node (node (lf 6641530511650192507012) (lf 17249018097) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 10201735192) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 1585320401457348640)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 131407143297191)) (node (node (lf 1335331) (lf 3277149) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 122610110881991) (lf 69826572574823)))) (node (node (node (node (lf 1335431) (lf 17114718415) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3539303) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665309) (lf 138555109113976) (lf 103916399665309) (lf 103916399665309)) (lf 136903762026649)) (node (node (lf 139273) (lf 1711436585126035516) (lf 139273) (lf 139273)) (node (lf 97318121808009) (lf 16107044869) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 118209782161559) (lf 3178761) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124826914795126800) (lf 15302008932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1477224663142137864) (lf 9445746397715736690848)) (node (node (lf 12684861595) (lf 3424567) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (lf 132506252353743) (lf 1117024664621449384))) (node (node (node (lf 73735) (lf 132507192107217) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 3449251) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 122610245066955)) (node (node (lf 10403111059) (lf 1720444884026638398) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 12080701492) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 10330428900450345598984) (lf 3391763) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12282388643) (lf 116558433779736) (lf 12282388643) (lf 12282388643)) (lf 5436448843) (lf 1603340847750348836)) (node (node (lf 6375858207) (lf 3162439) (lf 6375858207) (lf 6375858207)) (node (lf 12416639129) (lf 15301640264) (lf 12416639129) (lf 12416639129)) (lf 8043744303020015894674) (lf 1941613))) (node (node (node (lf 368657) (lf 9445818464106941382832) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 57349) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 51133398294557)) (node (node (lf 83418980732527781374738436) (lf 141304358969569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 15301927012) (lf 11611234469) (lf 11611234469)) (lf 1026937276495052932) (lf 8265145767599913156766)) (node (node (lf 7969822186296669536392) (lf 3178785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996995749) (lf 119858042454056) (lf 103915996995749) (lf 103915996995749)) (lf 15906480325) (lf 61029808136231)) (node (node (lf 10625473221738958618640) (lf 3473749) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (lf 990910679573217428) (lf 15906676909))) (node (node (node (lf 385041) (lf 140754200363224) (lf 385041) (lf 385041)) (node (lf 22542605918217) (lf 12482723845) (lf 22542605918217) (lf 22542605918217)) (lf 12685090993) (lf 139103053766869)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 12080783412) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 141302345490653)) (node (node (lf 120409073901723) (lf 3457321) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973103861782) (lf 126455917625396) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14966972615) (lf 1044962122311188646)) (node (node (lf 11476967587) (lf 3408225) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844155546) (lf 131956428636256) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976631447) (lf 69826572574767)))) (node (node (node (node (lf 1597603) (lf 9372026984762097385646) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3309935) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685058221) (lf 1117012018962530456)) (node (node (lf 1187977) (lf 139104127525053) (lf 1187977) (lf 1187977)) (node (lf 128105521225897) (lf 16912449541) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 6715326495144419672198) (lf 3195149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 16107315312) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 15369789635)) (node (node (lf 14832378013) (lf 3391803) (lf 14832378013) (lf 14832378013)) (node (lf 31339772715033) (lf 119859250413626) (lf 31339772715033) (lf 31339772715033)) (lf 8855446076609906966672) (lf 15906660555))) (node (node (node (lf 1122439) (lf 132507192074417) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 999920078253867210)) (node (node (lf 14161240211) (lf 140203773386943) (lf 14161240211) (lf 14161240211)) (node (lf 11745452195) (lf 12483354682) (lf 11745452195) (lf 11745452195)) (lf 55530505183301) (lf 140202833862871)) (node (node (lf 119307280507029) (lf 3195157) (lf 119307280507029) (lf 119307280507029)) (node (lf 6863008549520194945170) (lf 125354526933016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241755205) (lf 128108474425509)) (node (node (lf 14966595743) (lf 3408201) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 16912449608) (lf 136901614297241) (lf 136901614297241)) (lf 186923151433748) (lf 68727060930637))) (node (node (node (lf 9887797121271134814212) (lf 1728691) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059377319) (lf 139269) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 68725987057741)) (node (node (lf 117108257235091) (lf 17249067233) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 16107233392) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 32437539397651) (lf 3359011) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447573) (lf 131952670539816) (lf 103916265447573) (lf 103916265447573)) (lf 5436465223) (lf 1612349146650951718)) (node (node (lf 10805829785) (lf 3408215) (lf 10805829785) (lf 10805829785)) (node (lf 105016045559987) (lf 136353804124246) (lf 105016045559987) (lf 105016045559987)) (lf 1761367) (lf 132507057823949))) (node (node (node (lf 9961593105864873607174) (lf 1153058409375531192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920688686960707141640) (lf 14227767301) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248526513) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 3227907) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 12483436602) (lf 16040468655) (lf 16040468655)) (lf 1035945575395639430) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3178801) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015777091763) (lf 139650057355316) (lf 105015777091763) (lf 105015777091763)) (lf 1712209) (lf 128108608659625)) (node (node (lf 12013854883) (lf 3514795) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962176150) (lf 16175194343))))) (node (node (node (node (node (lf 548883) (lf 132507192058063) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3506533) (lf 1351717) (lf 1351717)) (node (lf 11658617006051033448476) (lf 131956831289446) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 136903762043093)) (node (node (lf 1433735) (lf 1040443) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 14630821978) (lf 101716168335525) (lf 101716168335525)) (lf 17248428193) (lf 139103053717709)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 14362001425) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 123709890896033)) (node (node (lf 4093911069) (lf 3391797) (lf 4093911069) (lf 4093911069)) (node (lf 100617327796375) (lf 119858981978166) (lf 100617327796375) (lf 100617327796375)) (lf 53331750395977) (lf 132506789388457))) (node (node (node (lf 303109) (lf 1657386792662171728) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 3457393) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 12765570287955624935450)) (node (node (lf 1543675923) (lf 139104060407996) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 1105937) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686377) (lf 17046683665) (lf 16174686377) (lf 16174686377)) (lf 14698520779) (lf 1859779)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 136351925076026) (lf 66524279119897) (lf 66524279119897)) (lf 14295916739) (lf 16040681643))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 3441021) (lf 56628003282983) (lf 56628003282983)) (lf 12819292335) (lf 1810525)) (node (node (lf 46731190509587) (lf 1153061708313116862) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703013) (lf 14362001415) (lf 3288703013) (lf 3288703013)) (lf 97926681115943859833552900) (lf 140202699612375)) (node (node (lf 119307817394325) (lf 3277079) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387141674337476628) (lf 139648178307096) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13758980293) (lf 130307497435301)) (node (node (lf 14966579351) (lf 3244363) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 125358553464916) (lf 136901614280873) (lf 136901614280873)) (lf 121510330785989) (lf 13429788191944442740780))) (node (node (node (lf 1417349) (lf 25233924152) (lf 1417349) (lf 1417349)) (node (lf 127005875298467) (lf 10201636888) (lf 127005875298467) (lf 127005875298467)) (lf 17248542909) (lf 105181121531399715726983196)) (node (node (lf 117108525703317) (lf 17249050865) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 17046683655) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 102815008792731) (lf 3309861) (lf 102815008792731) (lf 102815008792731)) (node (lf 828761849185206420) (lf 102266661453876) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448523) (lf 131407277777063)) (node (node (lf 15100813469) (lf 3359067) (lf 15100813469) (lf 15100813469)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (lf 1540282755446259734) (lf 139104127590573)))) (node (node (node (node (lf 1335429) (lf 17114718439) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 3424615) (lf 55528357404707) (lf 55528357404707)) (node (lf 12685107357) (lf 136355548954736) (lf 12685107357) (lf 12685107357)) (lf 136903762043033)) (node (node (lf 1695919) (lf 8389500989) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 15301910628) (lf 128104984289447) (lf 128104984289447)) (lf 1153025970829394080) (lf 9298167940976811344028)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 15033171985) (lf 62125695688745) (lf 62125695688745)) (lf 12101424440460528091144) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 3522869) (lf 6241624093) (lf 6241624093)) (node (lf 828762948696850582) (lf 131953610063926) (lf 828762948696850582) (lf 828762948696850582)) (lf 101553310987325458780586000) (lf 1080992019110461608))) (node (node (node (lf 1351813) (lf 1657386792527724592) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 3375481) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148527) (lf 121510733439179)) (node (node (lf 10403094675) (lf 8523735103) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 11274616839) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 52232909938719)) (node (node (lf 31338296188937) (lf 3293455) (lf 31338296188937) (lf 31338296188937)) (node (lf 12148170915) (lf 100065759117336) (lf 12148170915) (lf 12148170915)) (lf 14698504387) (lf 195720318328900)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974297) (lf 14362001480) (lf 101717107974297) (lf 101717107974297)) (lf 14430134419) (lf 130857723052202))) (node (node (node (lf 684626317392527492) (lf 9445818464107210014896) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 3383707) (lf 56628540203047) (lf 56628540203047)) (lf 17114325151) (lf 53332555816989)) (node (node (lf 46732801155093) (lf 141304359002337) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 15033171975) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 3522841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447603) (lf 11274879016) (lf 103916265447603) (lf 103916265447603)) (lf 14832771277) (lf 1062975421309026468)) (node (node (lf 53328528793629) (lf 3375445) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622809) (lf 138552693194836) (lf 16711622809) (lf 16711622809)) (lf 119311307415701) (lf 16175177901))) (node (node (node (lf 1679533) (lf 141303956185273) (lf 1679533) (lf 1679533)) (node (lf 8486322024707295297670) (lf 12080685108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819243169) (lf 139103322218715)) (node (node (lf 7822122132367603810436) (lf 17249018081) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 11274616849) (lf 7449485359) (lf 7449485359)) (lf 98531217821735768159698950) (lf 1585320401457250336)) (node (node (lf 120409073885339) (lf 3375401) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930791) (lf 119858847760436) (lf 34638441930791) (lf 34638441930791)) (lf 13893198023) (lf 1071984270166999238)) (node (node (lf 2617548835) (lf 3342685) (lf 2617548835) (lf 2617548835)) (node (lf 102816351084699) (lf 139652607492186) (lf 102816351084699) (lf 102816351084699)) (lf 122610110881943) (lf 62129856897103)))) (node (node (node (node (lf 1597575) (lf 17114718383) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3309933) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 139654620758136) (lf 139100906021045) (lf 139100906021045)) (lf 136904298930329)) (node (node (lf 270353) (lf 141304224653533) (lf 270353) (lf 270353)) (node (lf 128104984289445) (lf 16107217008) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 1826911)) (node (node (lf 118208171532435) (lf 3211529) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 15435874321) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 14832345243) (lf 3473719) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813353) (lf 12482838586) (lf 31339772813353) (lf 31339772813353)) (lf 132506252353741) (lf 16040960227))) (node (node (node (lf 188423) (lf 132507192107185) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 3473785) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672815) (lf 122610245066907)) (node (node (lf 12013723795) (lf 141304358887647) (lf 12013723795) (lf 12013723795)) (node (lf 11611234467) (lf 12214255623) (lf 11611234467) (lf 11611234467)) (lf 55530505150531) (lf 140202833862875)) (node (node (lf 10330428900450345582600) (lf 3490067) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12282388627) (lf 117657945423896) (lf 12282388627) (lf 12282388627)) (lf 5436448837) (lf 1603340847750348836)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 15435874376) (lf 16711622839) (lf 16711622839)) (lf 1744981) (lf 68727060930661))) (node (node (node (lf 630801) (lf 9445818463007429755056) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 1105925) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 53332555767885)) (node (node (lf 83418980840616371454885892) (lf 17249067257) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992683) (lf 15435874311) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576584) (lf 3211553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996995733) (lf 123156577386536) (lf 103915996995733) (lf 103915996995733)) (lf 15906611405) (lf 196819964190790)) (node (node (lf 88521357631641) (lf 3490133) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228358203) (lf 125358687682646) (lf 4228358203) (lf 4228358203)) (lf 972894631594852500) (lf 16980484301))) (node (node (node (lf 647185) (lf 140754200363192) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 12483338298) (lf 26940786663433) (lf 26940786663433)) (lf 12685090977) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 12214255633) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 123710025212065)) (node (node (lf 120409073868947) (lf 3506473) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396146674501730326) (lf 131953475846196) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 16040714439) (lf 1071983720075411622)) (node (node (lf 12013838499) (lf 3440993) (lf 12013838499) (lf 12013838499)) (node (lf 846779546229620890) (lf 136354475212896) (lf 846779546229620890) (lf 846779546229620890)) (lf 118211661586583) (lf 69826438291535)))) (node (node (node (node (lf 873787397950718084) (lf 1974385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3342703) (lf 95119098552483) (lf 95119098552483)) (lf 12685058205) (lf 1117015867454570648)) (node (node (lf 1319057) (lf 140754468831452) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 16912523388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161584323) (lf 53332690034719)) (node (node (lf 7895918115861830975622) (lf 3244301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686383) (lf 16643981329) (lf 16174686383) (lf 16174686383)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 12684861589) (lf 3178813) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136297) (lf 123157785346106) (lf 66524279136297) (lf 66524279136297)) (lf 1080987069898670224) (lf 15906660523))) (node (node (node (lf 1237127) (lf 141303419363505) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 3219847) (lf 25841275035683) (lf 25841275035683)) (lf 12819325111) (lf 999920078253867162)) (node (node (lf 7748434236364146507923) (lf 140754603065566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550791339) (lf 589831) (lf 12550791339) (lf 12550791339)) (lf 55531042054213) (lf 123710025162911)) (node (node (lf 119307817394327) (lf 3227925) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 126454038577176) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 130307497681093)) (node (node (lf 10671579287) (lf 3424585) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 17046683720) (lf 12416622761) (lf 12416622761)) (lf 186922681532436) (lf 68727060930605))) (node (node (node (lf 1286289) (lf 15168323762) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 1187845) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 68725987057693)) (node (node (lf 99516339626131) (lf 141304224751857) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 16643981319) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 1843297)) (node (node (lf 50031738724379) (lf 3391779) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 131407277777123)) (node (node (lf 123705863954585) (lf 3424599) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 138552827412566) (lf 105016045559979) (lf 105016045559979)) (lf 52232641372183) (lf 132507057823917))) (node (node (node (lf 1302673) (lf 1040509) (lf 1302673) (lf 1302673)) (node (lf 10920724715757726105608) (lf 14228168788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17248526497) (lf 139103322218709)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 589841) (lf 11745452199) (lf 11745452199)) (lf 1035945575865442438) (lf 141302345490593)) (node (node (lf 981886983952621714) (lf 3211569) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107957927) (lf 102266795671606) (lf 101717107957927) (lf 101717107957927)) (lf 53331750412365) (lf 136905372803303)) (node (node (lf 15235080355) (lf 3375461) (lf 15235080355) (lf 15235080355)) (node (lf 33539064504349) (lf 131956697071716) (lf 33539064504349) (lf 33539064504349)) (lf 972895731106496662) (lf 17114734831))))) (node (node (node (node (node (lf 548899) (lf 132507192058031) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3539301) (lf 29139809902627) (lf 29139809902627)) (node (lf 11658900734477227884572) (lf 136354877866086) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 119311441764505)) (node (node (lf 1695879) (lf 745531) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 15033171973) (lf 128104447402149) (lf 128104447402149)) (lf 855787295642878112) (lf 139103053717661)) (node (node (lf 84023517546408279781031942) (lf 3416479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 14362484822) (lf 16040583343) (lf 16040583343)) (lf 44535120437257) (lf 141302345474209)) (node (node (lf 6241394717) (lf 3424565) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (lf 62127843418185) (lf 136904835899561))) (node (node (node (lf 565253) (lf 1657386792662171696) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 3482023) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 122610379350227)) (node (node (lf 1812127763) (lf 1153060608667254972) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 1187975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 69825498701855)) (node (node (lf 13745439023113) (lf 3211535) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855234388183685070992) (lf 17046839422) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 1859747)) (node (node (lf 2214846487) (lf 3547567) (lf 2214846487) (lf 2214846487)) (node (lf 66524279021593) (lf 138550948364346) (lf 66524279021593) (lf 66524279021593)) (lf 14295916691) (lf 15235375275))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 3473789) (lf 56628540153895) (lf 56628540153895)) (lf 12819292319) (lf 53332555817045)) (node (node (lf 46732801122323) (lf 140203706269886) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 14362402902) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 119307280490633) (lf 3375385) (lf 119307280490633) (lf 119307280490633)) (node (lf 1387139475112755220) (lf 98967321215016) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14832738507) (lf 1062977070778040516)) (node (node (lf 14966841503) (lf 3342667) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 126458065109076) (lf 136901614280857) (lf 136901614280857)) (lf 121510330785941) (lf 16175177957))) (node (node (node (lf 1679493) (lf 25233924152) (lf 1679493) (lf 1679493)) (node (lf 127005875364007) (lf 11274616837) (lf 127005875364007) (lf 127005875364007)) (lf 12819308721) (lf 105181121531399715726917660)) (node (node (lf 117110136316053) (lf 17249050849) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 17046757502) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 1585320401457348688)) (node (node (lf 120407194837147) (lf 3162407) (lf 120407194837147) (lf 120407194837147)) (node (lf 846776247694688404) (lf 12080185396) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448519) (lf 128108608413863)) (node (node (lf 15100813465) (lf 3391835) (lf 15100813465) (lf 15100813465)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (lf 119311441748167) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597573) (lf 16040911055) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3457383) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091067) (lf 138554572243056) (lf 16980091067) (lf 16980091067)) (lf 136904298930389)) (node (node (lf 927837191354318982) (lf 8389369917) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160359) (lf 15435874309) (lf 128105521160359) (lf 128105521160359)) (lf 1153025970560958624) (lf 9298167940976811278492)) (node (node (lf 100615985504407) (lf 3547567) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 15033573472) (lf 62125695672361) (lf 62125695672361)) (lf 1477220814650114056) (lf 9445746397716005191840)) (node (node (lf 10805813403) (lf 3359031) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (lf 123709085573325) (lf 1117020816129425576))) (node (node (node (lf 1613957) (lf 132507192107241) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 3408249) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705591) (lf 121510733439131)) (node (node (lf 12013707411) (lf 8523604031) (lf 12013707411) (lf 12013707411)) (node (lf 102816082665643) (lf 11275395112) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 69825364418639)) (node (node (lf 10330428900450345598996) (lf 3326223) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12148170899) (lf 102264782405656) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 195720318328868)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 14630469704) (lf 136901614297269) (lf 136901614297269)) (lf 14698569923) (lf 129757540335786))) (node (node (node (lf 756683911430455428) (lf 8892402629997261095088) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88858040197222780681601030) (lf 3441023) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 51133398294605)) (node (node (lf 46732801187861) (lf 17249067261) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 15033491552) (lf 7315365933) (lf 7315365933)) (lf 954875284410613892) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 3162395) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973740197) (lf 116559507521576) (lf 101716973740197) (lf 101716973740197)) (lf 15906513101) (lf 1062977070777794724)) (node (node (lf 53328528793625) (lf 3391829) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614182553) (lf 139652204838996) (lf 136901614182553) (lf 136901614182553)) (lf 121510330671253) (lf 16980484325))) (node (node (node (lf 918828892453732484) (lf 141303956054201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 12214255621) (lf 1384489) (lf 1384489)) (lf 17248542897) (lf 123709890977949)) (node (node (lf 7822230218758660702340) (lf 17248952545) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 11275477032) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 1585320401323032608)) (node (node (lf 102815008776339) (lf 3408169) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (lf 14966972619) (lf 1071984270166999206)) (node (node (lf 1306066984232058915) (lf 3318163) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 855787295844221098) (lf 125359358771296) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311441649815) (lf 62129856897071)))) (node (node (node (node (lf 1335443) (lf 140203773452495) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3342701) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 139654889193596) (lf 139100906021037) (lf 139100906021037)) (lf 1117015867454570708)) (node (node (lf 401425) (lf 141304224653501) (lf 401425) (lf 401425)) (node (lf 128105521160357) (lf 16643981317) (lf 128105521160357) (lf 128105521160357)) (lf 1450199766641705027) (lf 53332690034775)) (node (node (lf 118209782145171) (lf 3227913) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702701) (lf 15436226662) (lf 11879702701) (lf 11879702701)) (lf 1486237360290627659) (lf 15504023779)) (node (node (lf 10805813397) (lf 3506487) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 116560715481146) (lf 31339772813337) (lf 31339772813337)) (lf 1008921229322190992) (lf 16040960203))) (node (node (node (lf 319495) (lf 141303419363561) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 3506553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672799) (lf 122610245001371)) (node (node (lf 14161207443) (lf 141304358887615) (lf 14161207443) (lf 14161207443)) (node (lf 12550774955) (lf 12214919222) (lf 12550774955) (lf 12550774955)) (lf 55531042021443) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 3522835) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 119856968712216) (lf 12550824099) (lf 12550824099)) (lf 6241787981) (lf 130307766132963)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 101717107875993) (lf 16107044936) (lf 101717107875993) (lf 101717107875993)) (lf 51132995510293) (lf 62129722662989))) (node (node (node (lf 368669) (lf 1859795) (lf 368669) (lf 368669)) (node (lf 100616656707747) (lf 1089543) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 68725987057749)) (node (node (lf 86321931657363) (lf 141304358904033) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 15436144742) (lf 15906218155) (lf 15906218155)) (lf 1026937276964839556) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3244321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 99517816152213) (lf 125355600674856) (lf 99517816152213) (lf 99517816152213)) (lf 8707854109071898132676) (lf 196819964190758)) (node (node (lf 10805829789) (lf 3539285) (lf 10805829789) (lf 10805829789)) (node (lf 4094124075) (lf 126458199326806) (lf 4094124075) (lf 4094124075)) (lf 990909030104334484) (lf 16980484269))) (node (node (node (lf 647199) (lf 140754200232120) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 589829) (lf 26940786647049) (lf 26940786647049)) (lf 17248526521) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 3195139) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 12215001142) (lf 11879702695) (lf 11879702695)) (lf 963883583311200390) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3522857) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835849238) (lf 136351522422836) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040845519) (lf 132506789404901)) (node (node (lf 15235063971) (lf 3473761) (lf 15235063971) (lf 15235063971)) (node (lf 855786745484361882) (lf 138553498501216) (lf 855786745484361882) (lf 855786745484361882)) (lf 122609976533143) (lf 13503521126143398363182)))) (node (node (node (node (lf 1089541) (lf 62129856946257) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 3375473) (lf 99517145063587) (lf 99517145063587)) (lf 16980091061) (lf 1117015867454554264)) (node (node (lf 1450129) (lf 140754468831420) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 17046683653) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 53332690001999)) (node (node (lf 7896026205551489900678) (lf 3260685) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879686313) (lf 16644186232) (lf 11879686313) (lf 11879686313)) (lf 13893214411) (lf 1892579)) (node (node (lf 14832345237) (lf 3277117) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136281) (lf 125356808634426) (lf 66524279136281) (lf 66524279136281)) (lf 1080987069898653840) (lf 15906463915))) (node (node (node (lf 1368199) (lf 132507191877809) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 3375485) (lf 30239321546787) (lf 30239321546787)) (lf 12819325103) (lf 999920078253801626)) (node (node (lf 1220629) (lf 140754603065534) (lf 1220629) (lf 1220629)) (node (lf 12550758563) (lf 1105992) (lf 12550758563) (lf 12550758563)) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 119307280507017) (lf 3277077) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638464533) (lf 131951596797976) (lf 31339638464533) (lf 31339638464533)) (lf 7315628109) (lf 130307766132933)) (node (node (lf 12819095707) (lf 3457353) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 117661971955796) (lf 12416622745) (lf 12416622745)) (lf 1531274456545656852) (lf 68726792429645))) (node (node (node (lf 1417361) (lf 2039929) (lf 1417361) (lf 1417361)) (node (lf 127005875314855) (lf 1089553) (lf 127005875314855) (lf 127005875314855)) (lf 12819341497) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 141304224751841) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 16644104312) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3457315) (lf 50031738707987) (lf 50031738707987)) (node (lf 6936804533563976614036) (lf 138549740404776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6375989319) (lf 128108608643271)) (node (node (lf 15100813471) (lf 3473751) (lf 15100813471) (lf 15100813471)) (node (lf 105016045559963) (lf 139652339056726) (lf 105016045559963) (lf 105016045559963)) (lf 188022797295686) (lf 139104396091597))) (node (node (node (lf 1433745) (lf 1024091) (lf 1433745) (lf 1433745)) (node (lf 10920724719606218145800) (lf 14362001413) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12416589985) (lf 123709890928797)) (node (node (lf 47832446984211) (lf 3260675) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 1187912) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 123709890961617)) (node (node (lf 1286173) (lf 3309873) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 12214403126) (lf 105015777091751) (lf 105015777091751)) (lf 53331750412361) (lf 132506789404841)) (node (node (lf 12013887651) (lf 3391845) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860085) (lf 136354743648356) (lf 68723570860085) (lf 68723570860085)) (lf 999917878962077846) (lf 16175194319))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x147404742af82da05cc290852700de0abc0474ca78a5a0afc00e4ca58a921902651c5491139328642d83e30c79327e22b8455011d327638e885c9937202446588bc993327fc64bca43145d325608080ff1859324e1b88757191f2654645ca27141d30be6178c8f17f13146102874c9867115c36788c6985f322c5fb8c2f18660af415f82b7161e2b3c544888318a22f84296852b0a4a313c00e808f00de05d419c86791919324605f8346991f110c6198c2f19162fdc3d28c74991730bc61982bd057e0adc5878acf151221f443f8bf917c214b42958525189e0074047806f191605d419c845703420fc2646c3f1038e18f2645cc2f18660af415f8b0f159e2a2443e887f17f22f842968c6b003a31660ba863c98af11041f84c2f98660afc5678a8918b230bc42d8c4f17c2220c5fc8c571913110c1f84c879216280a642c0fd06e5320e25e85b89903091c1b84c7f81fa31f60668c778bc216ec631cc6313b1315e5448acf18660afc6178c4f17c221fc5fb8c5711062fe41f58c7498af2a245678c33057e30bc6278be110fe2fdc4418bf918b231da617cc33057a0adc5878acf1512315c6178bf910fa220c5fb8be102e605d40b6808f188e30ec03787a90cee15dc31d4c2f98ae30cc15e82b7161e2b3c5448c2f17ee21fc5f0817302ea05b46358c4d188e01bc31d8c7b8aaa1ea2617cc59185e31e646788a0985f30cc62b83ed185e31be3d1885c985f30cc5878a89032a0fac61d82bd159e1ea462388c702de30bc0474c5798f230cc62c8c570c862f844418bf910fe2fdc6378c7b112a110c4614c7b98b2315c3218be111062fe443f8c7117ed31e66198c5918ae190c5f0888317f221fc5fb8c778f3231c6467889e98df31bc4528799118d31be1f388a50f3a217262bcc5918660af415f82b718ae2f84441887f17f22fdc6388c7318de31dc45c88a098ef30cc15b82bf057a315c5f0887f17ee31644418bf918e631d646788be98e71e6445a889e98e321643ce889f11720fc2637c7a9112a22fc636c3e710b9315e5878acf151219046358bf910fa2fdc62b867900dd316661982bd057e2c3c5678a8907ca31645fc840f17ee21fc5f08c4f0c8631ae36586c9011d31a648389850689319e38f885c98cb031c2dd4c6392222732630c74d0e8e1e1c1184c5f922227642ef4c438012085c6214c5998660f9415f82b7161e2b3c544887d11062fdc5f0841900de315e33b8641189f16c42d7801c98672c3c5448c33189e215c42c83f518ae31645fc887d11062fdc5f08419082e190462ec67700dd316662b8c33189e21641fa83f710ae2c3c5678a8908ae1154626808f0f5a316c5fb887f17c21b243214c579866313c42c83f507ee2c3c5678a8918a22fe422b8455011e147c2958c56989f30cc5878acf1512313c5fc8c5f189a1ec462c83f507e60cdc19c8c5d003931665678b0f189e2fe462f8c4d0f621eac6198a8918b631645fb887f17c214ac047845518a60fda62fcc4f17f230cc5878acf1512115c1f983f710b60cdc19c801d18b21ebc62d8bf710fe2f84365864298b7106461d4c59961e2a24296852318af2f8443f8bf70832105c0374c4f98662c3c5678a8910fa220c5fb8be1189e14b462883f518a70cdc19c801c98a321f45fb841918a5313e3d78c3b083219e41fa885b0c8130ce5878acf151230cc0c98c4f02e605d46238c55189a2fe443e8c5317ee30ec6284c558f561ec4171854900dd313e62b8c33986605d419c8be107de220c2218bf898672c3c5678a89188e30cc0b9816d189e007419b83ef18b21eac3d88c3b0a562fdc047887d18b530ce5448acf17c2220c5fc8c33003a0cdc22183ee9867317c0bc819503222f8443f8bf718aa2fd45448acf188e30cc1f78c5918ba1ec2619c85b06620cac4528b8716de1ecc3e7839917de218c517890713fe1cb425685d718662f0a62fcbe110fe2fdc4418bf918aa2fd45448acf188e2c3c0b28457038206f461d83ef18a21eac42d8331066e0cac3f4880d170e00745b78bf109420e64300886317a628b44888a090eaa138c5d84c5595122b3c6238c61066e0fa400e8c4f17c2317c441887f03822fe462a8bf6989f2c3c5678a8902e605b4624852d18761ec45fb887d189d31865448acf188e2c3c1f781bf18b21eac3d8854918ba007462f816d0a5601bc04782e10606080a62fcbe102f2220c43f819517f22fdc46488a098bb2c3c567852d0a522f84047888318b711545fc4c59837e2c3c5678a89060e023c409857117f2314443e888317ee2f840b68c3a98af2f8443f840f17ed315646488c098a72c3c544887d11062fdc5f084170a4a01ba628cb0f159e2a243d787ad0e4a1c9c00e817502de2f844418c4f97f2313640a8813011d249e4938c4b80b623e647c891a91e723cc0044c498e4a14b43d74c478e4a1c9c00e4c458012310e02d88f314762462620ca2d187f29344c74c3d94121d5261dc7d70faa01ba61cc52b0d9218ea61bc32b08120fc261ac859183d30ce25e8bb09863149c2554c2f811a1ea439387ad0d922f8443f8bf7119e22fc44f82d507ba0b02616c24b049a30ae004807b11ee28f44934c29924e01ea613c49f09361ea2612c5ab0b5a0072611c2590ee5308608985fc983f097c3b94c1d81ce175260dc177001601ba60cc02b015a06440bb807d00dd) (ReplayFast.packedGroup 6 0x29ac675839319c133ae5378d3714d6341c0128023068e2614483896f13760ed46d38dbb14e608ec4428cea9a6f36741d78da708923702670c3a114ce009c012887519c21e1c4dd8d37151536d62c586ec9afb282452689b89acb21643d549b581e629fc4da8d071af933f60ba8642936b341c4da8a870c12359454f88831506336e2d48dd6936b341c0138025004626d43028a7b14ee16f44e789d5120e24344c5834714d60f046da8cfd1b2e29bc54f8da71b7d26d668389b51312262c485890d19b627546fc4d7d9c4629dc3048a870726009c01088751afa29ac1d08a670f121e1c6ea4d7d872621d47118a770c0a29ec3048a870246009c01180211c4a16fc4e789071376144c2c58a930f121df45338d7d073629ba712c6450cae383454d4dd595262a2c2c58e051baa144a711c39310ed38864e78e1f948627ca6e2cde7137936d66bb89cf13aa241c486898b19fa29bc6ce8cf299fb33f44dd896f004e00940108dc504fa144c533858b1b691b9637285129acb297452a86bb0bfe21cc46088bd195a1d8c0dc8d6499b716842fe84d9004e008466d4e1d893213e270dca771c33162c2894e178b16385634a86ec9c2710544524e1182ea0fda707c7db00dd383620f88a092ef09f4487c90f12ed382e3e3884e92e328cc4b84e099a663312703c6a51165381601380250e61380e3ed88549c031f7c6e84dff8892358a6fec7eb0ea937ee271875899c3009c0108d8f19c22a3a6fccd7714f537de3f587569b4f10f46d34df58662114c1f84df39ba625ba6f8ca4b1bdf244451688609bdb1b346f5c817117937a6181808e9bcf24244fa4de58efa21ca6f1c4d90ea937861d788769bbf252c6eec90d146e21924cec99d080d376e1e088769bb3290c4c24d95883e365267ec025004633f26e2c02700423714289858b1525375e35885fa936b009401189b510ed37564dd8dd3948627fa6e8c7e100dd373e43281351b9b28dc6e5c9fb129537264318dc7921228c24a7ca3b129d37163be8789151e091c5334951947a25426e1c8bf11821b3c6264dbd9b7a112421e8dc1953e36fe4428a729b7b297452a8dbd153621fc440887d150629cc54f833107ee36c4460839105fa31aa6deca5d14aa36bc5398885110e2a7c54188cf117e230440a8c6a9b5f0cc46d74dbb804e0094010827d14ee299c28784e31b1e2a3a6dcc7b50e5d36de52985129b6b1e245494db38a5a19026d8c331071611dc1f84daf881e0fc26d6c7fd117d36ae192848e9b5310541f84da786620e2a6d2c6bf1b47204c45e4da1946a322c3ab4d9f899a01ba6cec329075e0e2a4b9c90b12e5366e3618d998a56190a6cbca5d14aa110c225844d14e6023c44086cd1536233c62688bc9b2b297400f88cf1142227c34286871b271f940374d9191aa363e3c08d8d879621d26c5c803117d3626342889c9b0f28bc6c2ca431481360e3048d8191da21ca6bfc60510f135f61da8a55003e0ca466a8d63060609ac00b81f106c20d9420e846501da35ee30288769af32614483896f04f935de01380230b7935d630288729ae71de443c4d71931e24444b6827c9adf23546b6c3c110e935ae2d085fc9ad3235443a4d67888630da6b2c60911a61aec38985fb0bfe159c2d584f89ac70ca41d4838a9ac3168430186bb0bf533ae675838e9abf00940108d5d94b609f2684cd0912e5356e36386009ab30dc46abccfb131d35561928490918b297452a88c50d9a1b3c04748c594ba295430084f50ed6023c22688c49a9b168c6a64d5399b20d0a6a8c7fd1179353e29686429a9b19a431e498d921e26326a5c3cb064a0a926a4cd45139d351e69e8a6a9a8b241c6a1ca2f10c93506210806e9a7f00940118d3d90ce34ee5178a43130a0d1a69cc90d13a934de48389ff0e6134d647088769a6716f4698ca03144e274a683c8d511c2341a697c3471a5b2754695c9fb131534a64dd8d279486273a692c3c510f1348e64389889a43221454f4d1f8b42180c2fd86bb0d622a7c4418a829a3b33c42874d1b949a292a68cc7551a2f33245164d15804e00943988d139932219a688ca311a1f28cc5114d0d8d8a1802685c9bf1a13289c51a4d07953e21f454d4d05866a0ccc00e4d03945625aa680c3b510e933fe3fd876e99fb26d443a4cf399e629aa67dc91119f328b44334cf78f6633d6467889c99e70094011834699df0ed443b4a5b99de25ca529c9c112e926d61e0834714d523f63bc88728003296c01380210002294c03d892911fa26d443484ed146e143c4e0c90d138133c64df8cef921628d44334ced8f9e227a675c449153d33a627385df0ac61d52673c3c119cb23ac43a4ce3945626d2670ca7709c6143a66fc6a909ce177a66ec3a919ad336e4df850f14ed33664338c97992e2612667c0270042333a66bc41f0921335619483af0719334e474887299a3107c44f4ccf8a1e156c2894ccd87fe0d0a665c395048e0d1c3ac8983199329345044cc78aa201ba662c4bd0e61330e0d0868f0a8e15543d74cc191a632fe30a8876997b1eec3de805a9947151c6514cbb8b4218142fd4cb98e961d242a987dd00dd32de3a587490aa6133a656c575195932d640c8575011d32ce15f87b0996309643c08772995f1fec3d84cad860e023a655c8d1117932a6391801c855f05b40ba8173055e007415982b900de)) (q (ReplayFast.packedGroup 6 0x17842ef80fd09b22bdc1bf87751e3939fe04f809d09210e06313806100ba1a2c378869100fa020436d88cd1e1e216c42b8b03160e1a54322889b07023c4457580811cfe3c7c4ec8911139a3c947498af29e4b01fc02f8f249e3f3c7c45f4f25882a3c8e16087ae817701f402e80bb02f13c8607e85e09e3f177c4068f1d962e3c6e2718afe9e3301f455380b702393c465818b07013a026c03e8aa71e2202c40a7815701e602dc0908f1787260eec58f8f138bc237766ee89e09e232c1c04e809b00fa2a9c788814f02ae02dc1d681209e23027404d80bf1e250e065818b070d2a027404d8f1115d60e0405f80b11e2716ec1ad89cd02aa24440798f128703027404d807d154e053c0ab8381016e0482058c05d14c202c40784f119e223c2c58f4f1592223c4e4ec85e09e230fe4224841f15ee2bcc1cf8f0181fa03342f08f0106893c3e00d80170c4e018402e868b0d7616ca786c08100fe017c45f88bd113e227478683dd058207fc1008e7f0f513c3604080610f5a1eac31484a90a5d3c2e22f88769e13028404f87fd1e0f1f244284f058d6a1c42781c7e90ea93c0668f89829dff16c40bb4efd81fa2bda77dc7e911793be61da8af69def0fe44524ef5878a21d2779c1b10dd93bc6720872e9d2b027c04d8393073e3a52777cc990e5d3bb613287749dd709943b94ee780c201747734ee98cda2282773c5cb0d153b96465889e9dc7232c44e4ee1875e0ca41b04edf961e3b762c588249db7162c4164ed9813e026c1dc82a69daf027c04d825f05393b56215842f1da71234768c40f15f53b3e1d484909d9b0e4c4324ecb89761cb2764c4b109b6143a763c27302613b1604e809b00fa2a9c0738365029a0cbc19481209d8712b42eb4ec18f66229275fc2470eb13af632b8b0e9d770cb4197801c9d73263c52689469d6f2a8c52e80910186032c6224d0f9a1e252275ac60515fe12f458148f7947a23da493c92700f53ace07e85e29d6335f42844eaf89c6162c756c825143e30f65268c3c9d570f141534ea9813e02741cc8e8c9d4f03241a24ea5819a16f2751c23b0ead3a8634a863c9233246402d4e9f8d2a1c4274ec09f013a0e4c1cc8e9b890e10f457b4e99874a219274bc44309193a56152825f15ed3a4e06685ba9d2312f439648f59a661cb2479c8f511e53a3e27185de9d1b3a1c57b4e8b90c20334744ca371a7216ea743c449091d3a1606683449d0712f43968e819a6216e26cdc5a91b3539fe42e84a71cd618b444e4e7d9a461cba73dc49b0a8a135273cc5a30c7936264728e791a821f7c6c44e799142227c3438e009c0716547014e77816a046a73ac25f054935062118d409ce7153c2a587469ce3201c131876e9cdf0ec41c44e6d9cda1a043f1889c9cdb364c44e889f0d063502735cca30a5d39a645e88c1089a32b2733c551099d39962a884d49cc7201c4294e61813a02845838b0f0c121c4a72dce570fc61f9472d4e5f8e2e1d2a72ece570fc21f7c72dcc5d00de396621188a09caf227444f842118b939561d080450269394e5ef8605179d39462d486430c761804059867902ed393e0db81c30919317633c8c5c9c9b11244604e4b8792079c0aa4e49883e0d8a6b5c6071ad5391e3fd876c9c8b19ec2e84dd1833615546e84e43864a1222720cc9910c138fe18f82a69c7b095c1c64e3b94f6009c0118e398b7a38de4e78907145e218271acdc710c138ce51389be9c63143c485c9bf121638be51a88609c5b1ecc3a34e2b84761dd2714c2650719389e34b86ea9c4b349c5174e2385be01ba70dc8a1113e19e461d4df98cee22926ebc3cd10ed37561e388769b830f1c43a4dbf8e3e1db26dec4490715365e30688789b2b244450487589a8f1ff46554d3b920e261466649dd94662772690cc630bbd347e52689d89a2b162c4e88de70dcd26d666489fc8e67072c0aa400181e6297400f8123136a2a5c00080fd14de1ccc1c983a514d60ca46ff8a9f1b7a221443e888314e62a6c541841502da05d41b18c3b1abe03b2543ce0515151cce00080fd14de26d454b80f310ca1ccc5438a9e8e670094011888510fa220c5398a9b1506351c0138025082a21945178907139e27fc6bb8a7b0ce622943d987cf0e662a2a21cc07b087233ae4958a1913452a1e2248d6314d600940118d3a94ff1f2444e4a6789c61d52497c71910b900064da8a9701e629fc0008393074a0e7c5358a6f1b4e358c5398d971a4100064da8a9710ca29fc07989b5152e24bc54f8d97004a008c0108a2f146e241c486898512960d1c09a8a6b034e358c0008a6e925f009c012802311062a0c43285a9145e241c4c289cf068e16f45358dbf14f500064328a7f0246009c0128023004228bc51a8a37120e242c4868985139e26fc4a583470b7a04d45358a7b0b42347c5438dbf153e24bc0008ceb11b22a4a497c92f1a2a299c54583bd045a338453988811b2a2a6a6dfca55003e22144418a7315060cac42e8c4701c205d405e4d5f8ce62292667c7c70e9123161de8daa800329fc2d089bf0396297452a801f151e33ac5498a770002013453383bd064a1dfc24782a508962312000c9bf199e357c12180009aab0ef46aa4dbb857e34de612885c9a0f0c642434ceb804e008470d4ce1865610241b0492f848e357a482c07b120a24ba4dac0f3136a03f45378d071a6e) (ReplayFast.packedGroup 6 0x2bea6e4cfb515ee2c8c04f809d091e12341c983f91f6e28fc6e48911163e263c1e583cd117e2bbc575880301fa2c5c7dcc24706e93ede050809f1f66224a6e4c3931b913ed62248dac9f671ecc3fe88509f631ff44294faf9e760dfc040807d0ce619f43694fad999228fa7d5c07d154e04e4055811a9f53293450f4fa790361ea27d2c32b07e13e8e5918fa190fa2c9a7cfc42b1f3b0fe42434f9b813a026c1c98399073e2bcc57586071f33039c0ab4f3b9e763dde5938f771f2f21f45914dc99b9229127cac42b091d3e4e7af8b0e9f23045c6234f8f887a2bea7c6cd8513e53e2e1da88789f13027404d81131f0f0eec0aa4f7786fe020403e86730cfa1b5a7b0c78115dd3cee7bb8b1b00ba018435d86c50d1e2c3c1bf86950c8a3cec7b04e87813e02744678e869eff0074654833310b93df621583709e7716840408aa700ba2984464860510ee21cc79d8aef079e1e1c1e283b90f023df42fe8e1d09f2175400c80ea9efb01f4553806114c2046c00c80ab09a2175279dc8c90c0a21dc1c98b1b0d762c3c2d0805d14c23cec58b8ddb15fe162c1da83cd15ee2bac12380451efa24444dc8f7e9efb3df458b4f858f66227a7c1c42b117d3e0626c8f029e772324302887310ee0e4c58d86bb161e168402e8a610ef22bfc589858b1bb60f345798aeb042a011479d8985120e26ec7bfc5130a2212b426c85d50bfa02ac0754f3b813e02740308a6106860d1c1fc80bf091a175445d84d10936319c00d8f3a9ea702fc7a94f7d931e28241b8875708563dee3f488be9ef303841b34f7780ba018435d86c50d1e3dd64658f089edb044c6b54f53895a17521c0c2150e5d0dfe030805d06fe0e0435d86c50d150e061c08b030d2a2c9c7a98b1b1eda1f24050809f11ca21443f48ed3149624444fe8a2d10c22c7c3c48783113e2bfc5778b13083e12f45798f73842a1cc2769c09f013a22cc21588851da53dc63d183f69edf18346ea4f6d8f92028404f88e510a93dae050809f10a622544274f678efa214a7a9c3811ea62c3c030805d0d1618a43228f669ed31c7c58b4f67903a2c0c34a808100fe3d7c58f8aff1eaa27cc48389cf0b7212b425e8b130f9e1c643a387a90ef2206a7b2c7b30e593d8e629885c9ec32c7c7afcaff1ebb3d547adcd2110c13d6606683469eaf091c3ab4f558b161b9a7a9cb2706fe1ac47a8c8831615264e51989929e9f293c7a6ca3314193d2e10a83431a4633127a4c39910c93d1e0898f45876605527a1c0cd1cfd3c6604e809b07260e9478c4f418e3e1ea279fc7c9113d3ce604f809d0726335a78ccaeb0226055266ec09f013a33721c0c37f00c2017434986b10d210dfe040807d06fe0e0436c437f80c201741bf86930d6a1a421bfc07d01020e0436986291e321a541bf861716062c3c04e809b00fa2a9c02e8a611e663ce400b832d066603c40908f3d829a186279cc8c910ea2c1c3228f3916263cec4068f2d162d3cee42c807f00be22fc3d883e705813ce658386450ef21e0c58b8aff16363cde2718f358b16177c4ec891113e21b9a799c3cd0c3124364ea8edb121a28a2798c05f14c207d41184f2f93c227ec4cb437f86fe21746338719162e2c0c58386950c8a2c4c796cf2915fd3cae1238aee9e53138c25e8f278bbe318c2dc4ca9954e29843908ca887031bc41c04ecd8652379e38b885c98ef055457543819bce2c0c5838c77163e0e0434a86451d9a2bac4308f25813e02745168a2f1222241c4ec89cf1e4216ec57b80cd15e60ea42478491087a107c78fcafb1e3b22045914f199bce2c0c5838c77163e0e0434a8645010201f436c8ecd15d63a344328a2d145e244448389d9139e3c842dd8af7019a3c5e6ff8af29d1b027c04e8393073e3a32766c09d013605540a78393017e39fe6a485ba9bcf020403e806100ba1bcc36c88cf0d2534866f38a3098ef020403e806100ba31dc37986d911921a4a63bc877160e2c0c34a864518ee0f345754c7d9a4216ea63bc3c115e603342dd89cd122227642f080fd1df10e0658186950c8a020403e8aa700c2017463e86d90d2631dc58f88c9070221dc78b83b5023d31de58380f3013a026c63b85e1017e276473f891115e628b40668ecd15d531f60798b03160e1a54322809d01361bcc1c08af318fa2c7c2f08c7713b202fc066891115d628b47664c7d9606191434a86f307022bcc0798b071e2e31f45754f17813a026c02e8a611e2e042c1dd80f102ad3c5e04e809b00fa2a9c09080ab079a055a788c80d117d0e0604e809b00fa2a9c1c08e7f163e378408f83c702ad39fe0798b07013a026c03e8aa70bc2276448889cd145a16e473f811f1d9b3b340ab4e7f9cfe0cbc0858aeb1d9a2bfc25e8b1306ca08b45778f0f874e219a73fc09d013601f4553811d02420eb40ab438181e63c3c583437f96062c1c34a8645013a026c040807d154e018402e86270d221b6c34588cd0de20e041bf80f3016e048478c8e7f075a055c787c0bf18ed39fe04e809b01623c5c0ab4d459a3e28b21bfcb031cfe0e4c04e809b06fe2bac0a780bf016216ec6ea89cf1a8a2c7a1bfcb031cfe027c04e8f0f0b760334579848d07261a5421588bb06fe27644f08911121a28b44cb8f11190a2bda788c3931bc2219c58f4f0f9cfe3c3c04f809d09193c3e4e6891113b21a5445d837f90ae))) (q (q (ReplayFast.packedGroup 6 0x2baa80dc0a1013e1ecc3fd884e8b8b17147f550198652217280bcaa7010213e278ccf9b1e322bda80ac8ed0e25404e195892ea0230cc4497500f91b62c9a7efc8ed163d3f5625690028b8b17144678fd9161517167ef8b1f0b8a0dbc585837f014202743228713161e3f5458d8aff117a2c9c34d8f5c9fab028404f8fd49fbf17147ef500d944e2892805c4e3200f162c2844fdf80fe017c530808100c21f3c38c87ab0f5214bc00d849b094e0b046308c91865621722e2c36f06fe01fc02f805d14c22a9c04080611fbe1c646488b1f0f9e401c40d87790e8e1d244398ffd11be1a2c26585c50a5e21743d7900998a60b02803c8c9113e21dc22f88c099231c643e78b0b19223f62802c8e70e25400e4308fdd9c4a16e2648cc91162e0dbc585837f0142027404d805d00c2400c587868b119e227c46083f9083e117c7f68af310ca28bc521898506860d1410280bf0e9a1d240ab85c50ec62bac2fc8fdd160d32467ef836f06fe028404e807f00ba02040308751103632443459003919a1c4a648c0811fbe01fc3a8881b16360dbc585837f154e191433e8b0f15fe324470e85c50bf22c1c800c6971e6d324657f8b1b10be1d1c3a68791040a08b457988611eba28bc34b8a43160e26142d08fd1192217527ffc32f10b93ff60408061003607cc29787ae9fbf2c2c3fe8fd89cc31f64050809f11ba34de3c188548b8316842fc436f86fe017403085c10dba1c041b78b071cc2180c58f86910e0219143018b0315fe182c5758cdd1fbe34dc5894d2b8e2e08b43bd874a93ab275469583449a6f33743e7871910ca3d0c5178af3148634dc4e784ad0b713fee20f8af29a6f2984553889f0e9a0d4c1138d369fbf12f46a4cd490b713f3e797837286df2c2c7ec85c106de2c7c30a8aeb00c20174307869116061c041bf8645118210ac7e08af719ae2bcc7e5c3971f95335e04f809d0782335a2d9c017003616ca7e5c0fd019a16ec1b98501987e27321b7cb0b0b821c041bf805d00c2191428086ab164e3f7c58186911f9e2c2c3558b270d523fb44328a2f146a28b45218a27149a273c507898f13b216e41b78fca9ff31dec3a3436f9fda3fe421588c30fd23fec2ee836f0eb53fee78d85e29ff30dcc551809114ba177457f84af192a1d627fbc373192a0dc27fac92900f53f7e58585c10cfa3f7a7f9c7fd11853fc627185e29dfb3bf42f14fef9a322182280cb0b0a023f6266ec39f074a2bdc66e8af28a031704380805d00c214047f786910c223a345754fef8e023fb61c98ea91e733ce45794f2581e60532280c5c10e020dfc04e809b0c8a21945178a35145a290c5138a4d139e28944ec85df0bc203cc7f5867d160616ec2dc80bf1e4a053457f8501117a23043f487fd163620943d9845f113d3c965818f2515d53fae5858fdf90fe2c8a7e5cb171dcf203445e45c196160dfc04e809b00ba01843228b0f0d161a3c7738fcb0b820534303861307262c1c57f8b1f0d2e220c5938867146228cc4fa8f551fbe2c6a7e9cfd31ea93c1e3f48f068b832c3c7e5837f0b822c7c3028b070d2e3f643028b0715fe232445e87e9101a2c5c7f4c4e31fcf177c4ef8a27141e1d527f1c0fd160d3f863ec8ee48b83220c5938aeb0b822c3c1bf86451fc22c6c7f188cf1fcb3a344344fe3946a28c45168fdd144e28cc5268b07137e27d44c78aff0c023f442c584d9119e1bbc28888c1025210ac7e6837315ed3f864418b2706fe3f7e4658d509fbb28b452689d90d2e3c847e74fdb80f624ac50c895903a53f2e7e58fd991062c9a7ebc7e910a13f563ec88509f970dfc3228fcb0c0a2c7c7e880f31f9a233c57b88c108563f1a7e9cd2110d13f467cd8fcf9f9a2bda74ac3a71d2a2bba7e6c8cf1c993f2e583869701e6178457f89d9149a27c47aa8f7516353e5604f809d1f293f2605d88c09f8f355c1b94fc5946e1bbc4fcc9fb13f13dde22180ba98df216442b837f0c8a2a9c5308c470e3205d458986430f6a1e9c44983f907e9244642e8c5307d2353a05dc8d511b23ddc1bf88c712220fbc1f88fc5017631ba7e2c62f02ea372442e491191b624426c3cd871125244658f837f118e233c4884fc381e60dca7d7c85b0a5a31241f6864292230cac579833115ee0e645538a6118a6216c42c87e906fe018402f805d0d261a3c406852d162e190c43183ed145a312448887e71412132c6f184aa9eef0dfc553806100ba298444c8f7710b6314c1f188db1a9e1a3a7bbc89906fe018402e88db0d261a3c2d18f769f270afc1fb4f77918e21746e481751e77190c3d283f69b932a9c5308c46947f08545774987813a026c1e386131f312426102872e920f1ed4589437f9eee3ebc5918fb71e762c1c7bb8f93163e3f0457b88d51b922c6c7d7809f013a017c02e848f091a0e4c1e083cb079a0fe42148af315de2bac45f80fd0fd20dfc51f8a41148a24444838909131e28844c383750686091c102821504e22c5c58988270ef21c5c3d9874886ff0fe41bf8dc916363ebc5918645112621fc3d987b516162c4c38c86291f7e0f843d74fc191aa027c04e8449076a123a7c9cf931f5e2c8c1bf866910fe2c2a7c9c6451b922c6c34a8f929f7f168c42e4dc99eee23647d78f771e762c1c3228dc89f63028404f8fb09f7b114c45f4fbb9a3e27c26e4cb231b923ede2218fb59102) (ReplayFast.packedGroup 6 0x126432185d507c60fa47d58486a07f0dbc7e1837f160e16a42fd900914c22a9c81f810d204d41064758de4a07f16a42fd807d14c22a9c030811b015617542d4801910ba1c64268503791aa22f280ac8eb1bb540261bf85c5163e028404e805d00c240543494fc39646171458f8f639f823e8279cca331379171658385c51e713d7e2158fc29e733e447d1476981c20d8a2e2cb071ec6171458d8f91164e0dbc57b85a906fe1da42fc860101e63d7c4728861145a29344c7837307323ce24ccc9a713311da61b785c5163616a43b490090fd22c5c815c4d91fdd402658b84d906de218451a8a27141e402444a8f070ea9402603f805f14c22a9c0408f6b0e4a13e27b5c85d0f521eac29681ff20111da61b785a900fe017c5308aa709e61da442e8c530f921fec3d581ff05813d8e1b78b070b8a2c6c2d4837f1ec6180481584f31a0a21743b4c75f0ed23daa815c36f0b520dfc553808109f2129481b4f63960e171458d811702262bac81584d91ec6239458b8f0719ba34644324f6386de16a47b1502b960e0dbc2d4837f022e01f45308aa7188e40aa7dbc0f30c013e462e28b1b0ffa0dfc2e28b1b1ca3236445e4de396460dfc77389ff9eee3ed22e2c36f0b8a19cc5918fa31f6e3f247da45c59bc60dbc4ff8f910b8a21845168a4d131e21642d4837f00fe01f45308aa7188e394422e8175081e190c77cc7a707e93946553871f0e4a0dbc2d4837f0102394427c86009ca32bdc1bf80f31df1378e1b789ff0b8a218451a8a27141e16a41bf807d207e2c9c4638fc90fd21c7c3d08b171bc6394281fc85914c22a9c4428afb188e05d4321903d8f4e0fda81dc7eb1ed1405e42c836f14c22a9c2159017164e10bc57d840f07e205d4623501788560dfc7cac8cf11813d7e2158af7013e02742178afb081e121c0a08f5e8b8b0dbc2d4901710ba0dfc1b785a90c0203cc7c88af713fe171404f809d00fa2a9c73b814110c228b4526898f1f2a0cac579839906e610ac20784869f930dfc7e44f9595ee16a430080f3016a2a9c03e8e7702823e542968e50a07308b414e4f9594c22a9c629801d15f60cb4579839906e610bc7ca88cf164d405e1b789ff0cda2c3c58185a914c2018426c901709e6133c57f858b10c228d442e8a27137e142425e8b131fa21f3c3a3874d0ef63cc2817c07d00ba40b605c8176a02f13641b789ff0cda2c3c58185a906fe01f402e8861146a289c4df885d202e0064250864315fe05dc2c58509097a2c4c3e78fae9f230dbc4ff85a906fe40bc4308a35144e283c7c8902d206a16a481bc4a10c8640c442e502d86fe0dbc2d489ff205e218451a8a27141e3e442d4902ca06b341442e4f9194c22a9c81a8f910c0140d658b84d90eaa1fac7e68b26a05f0dbc2d4837f205e044c30084f31a0a319a819cd0b0a1134165308aa71a0940c603e805d06620cd40bb502f86de171442f89ff0cda187a816c07d14c22a9c815c85d205316a4300811706620ccc728852d003927fe58185c500ba018459186930c162bfc575836f0b520dfc03e805d0c8a21845178a4313fe28fc58987191d162bcc814832b065e3f440bb8d4ea0530dbc812c5a910b928fe3da8e908b8b0dbc1bf8a3f0b8a16a42fd811716462984553888115f6311c802c33110b93dfe3d987e90f553d8e5308aa709e63dfa64ec7e91049171651f8b2306de0dfc64e8f63162e21842d485f909e62bdc5168a4d131e1c7c2e283991fa22bca7f5c4bd0b7d17160798af70b8a3e827e8ca61154e3aec42e45c5901a17127b1caf7193a03cc51f8b2306de16a41bf85f910fa2c9c7e88863145a3d8c52687e9131e17162e288c69fa30dfc050809d00ba01847cd869311b61c4a7b1c4d91a3132a61e48486993b0dbc2d4837f0bf528fe1b785a906fe17ec51f8b2706fe0dbc2d4866d161e19cc5818861146a289c50789bf14c22a9c65481170bf213646fe8b1709e62bfc00e858b0666142464e84bd162532a657b8a3f164e0dfc1b785a910c228b4526898f013e027403f807d14c22a9c2fc8ca907260e741cf839915de2bac579841f021a121c22e8ce10656087c42e84a5003932a657b80f306e62bdc079836f0b52027c04e842b085e2bec20784871ebe32a41ba4f5f80fa2a9c08d8e771ea302cc1f84ca994c22a9c08683c915de091c58b84f319523d8a51fc37f06de16a44308a2d149a263c2fd80f3147e044c57b8ef9919e23047f685c4947f03cc5758fcd15ee0e7c46788c10b8b10ac1b9436f86fe028404e805d00c20dbc2e2868b200a1a422e2cb0b0c8a3fac33e8b0f1df22c7c7a88b1b0b8a2c1c34b8f5e8b8b3fac322837f16160dbc2e28b130cfa2c3c77c8b1f1ea22c6c8128b27013e026c5308aa700c216847e885f90bf640a458b84f309a2175443480bf015628bc654801d148621744c281fb06660cb40fa8fab15e60a7451f8346a0530dfc1b7864516163fac33e8b0f1df22c7c7a88b1b204a2c9c2d085f909b23f444318a35144e283c3aa87e9119e22f2813cc4710b9409634d8f5ea047322c4ef4cfb99f628227a8cf5111ca3faa7a8cfeb1616220c7848b269df317141b7837f20463d4459388bd0ffa22f4406887310ee0f2c3c64ed5813e02742158ed51df2123a783c0a1013e3c1a76ac09f013a3b52811c8e11fd5408629787a8a03f38d4522501d829e)) (q (ReplayFast.packedGroup 6 0x1f74707509d8fd210ac5618b0314fa42745e788b30d2a21f44418bcd1782428461d879702da19e431f50a195862c0c53e88a518ba19b415b8bc318921a846298bbf07ea16a40ba9026a13f0e6421e8b80a13b115c626509b95862c0c53e889310fe22043228bc1172e329c0b98c4c994f18f431f885b0b62329c1fb5099862201ec492897a936728ec4d9509791c2235484acbcd212721f45e7509184be0e22847c265072142362d18673114239e4845c63b05c6064c651806ea113138c4308d450bc93bae3918eeaa10f13dc2b38575109d4216343868500dd420e340868300dd420634f86ed20ff156c2ef507d88ee11941c4507b90c641e668b8758a0ef0d941b0819d01d941d6223810f071532de65b9073805e1d2a838c54f0b2d41be4688daca0db1e2477a506b897a2eba834c2210e91419e694850e9bd300fc6f44f098f921ff47848ee4a0cb202c22a88bea0c700ac01785d4a0bf16a431e4f099e12234445e88bf0d9a1b3c82f50618b4218142e9505f889610842118461011e2964700806f113a416e2a688509e1323447844c9f811e327c82d505d88b6416e36788c0a0b308548288380a0af2b7c047505583861802829c1930c8137ce6f9827c924b28ec49250519a460d0a4dac755136a1cb2827c02b033a380280bc02b005e175a6f1cb17202e2c9c7e18de2a097110c4634e519006394280bcfc31f2d040e03d8103125628644a24def9bde27627e1c36f0ce624443228fc3163d3fb64678fec9f9716e469887309f872c4c7e18b029f9303cc2f14fc3a00612f457f4e8188a60e4270fc3e902ed323e81185de940705540ab80ab024124465018b1b0a020dbc4888673160619b45878e1f162e0dfc3228e81119223047e1842b19ae3f045798af71f962bac1e68aff10ea162c2718f6b16261e1c5778247072a1d6c64783709ed712f42848ed39a5216e2740c91111c2387c58b8a0316362c9c3f5836f122219b458785010d4219147408ed29e5b221457d4e81949629344f88f6a9cc3232445e4a0392222374784836f122219cc5818e61162614043368b0f1c3e2c5c3228b270d423cb2488c91116360dfc5014c6f91d62152501cb2310fa351c59349119c3e2c5c1bf89110fd6280c7e149ff84761d62488c5011c3e2c5c57f84e31221273e7e08b2692232c8c70f8b170eaa21f45058b27148629044ff8b2306de273c2d1837f14c22a9c43e8881164e2bec4608c6f1221280e46a8b26939f2c8c2808e1f162e0dfc050809d00ba01843228b030d2623b4389861515d62bfc2718a0316263a0458d89cf0eaa3f0e3f487eb117a2c9a4e7c07f154e282c5078a43144e273c4ef85bb0bc602fc06680f301fa2bcc57b8cd506520ebc43a83650f0e089c1354e81962e138c5018b130142027c3c187c710a9280e050809f097a16e44e689cf13a629345218a27141226ec50187550a1e28fc3f4804516362bbc3c488529c3f0dfc8278fc906de1c7c8278e1f10b629845538c4f0c5a18bc740903115f53a0615f87af11360fd270fc36f209e19cc740904b161e405c38f85010bb60dfc322885d1c3e14b4321902f1f5e22544398f339e6621d270fcb1316061c7c2ed8aa701022bfc27b84bd0eda16e43fd880d139e387c7e14ebb94c22a9c75d504f9d02412c80b871f06de14041bf805d00c22c8c34985a310ba413c38f85db154e020427b9029a0521db2827c71f00be01842968643205e0fb47d78caf0fcd3a0680b8e0b20962c3c38f836f0a0201fc02f8a61154e19148278b230ce61f3c58187470e9212b42dc89cf148627cc740880d1ed73f0c57f4e818e3e1dbc7408f6aa09f0dfc43e8b27209b203481b4e0b8142027c3fd8e0aa0970dfc1b7903f164e41263368f9693a328cc4e8504787da217281fc8d31dcd405e1b786450ef21df45898b1b15fe405c59187b5207e2c3c3348e83160540fe3bc877d202e2c8c02f80610fce1c7c1b7807f00ba298455386dd0d26168c7b59029901a3e8280bcaff0ef22c4c3be850106de0dfc322866d0ce62c3c58184bd0b72273c52189f31f863f264648ee69f872c6c59386a11ea93eae698872c9d0307c462745c594662802280c36f06fe01f45308aa7160e16a42e28b1f1f563f0c3068fc90c02140442e90291ced14061bf836f160e16a47d585c5163e3f24300885901e63f0c57f860d15d619cc5818a61154e19146238719022e02ac5898af71d6a405c7408cc5040a40fc57980cd072e0dcc28085bea07f3eac804c41f06cd3f2655380811f92129438f84f89f933eac1b78b070b520dfc03f8a61154e020442e90090c8640bc1f483ed18a63f2427987b118921f2440d500986fe0dbc58385a91f562174804809f013a01fc03e805f14c22a9c04084a109f2314c57d903f1ed6226c44a8ee708ba123281fcaa70102128427c880d206322145934fc386de2c1c2d4837f0bf217ec5308aa71f86045c8049026929328cc4a45009a06240246824fc386fe0dbc58385c5163e3eac2d485f909b217ec3398fc31605402625086429f872bdc03e8aa711c2335c43b8af3079a0f2c5758e7715de033442e87190e3e2c4c58b821519953eae7d585c5163e2c1c02e80610c0a18243494fab9f862c8c804903f1f563ed2822c8d51181410e46a88769f570dbc1bf8b070b5217ec2fc809f013a29845538c530942) (q (ReplayFast.packedGroup 6 0x2eac62983c91666409c5c083bd16d211dc84d8928937f03242018344925322a45e58e99145a29344c78a31146627d451a8a27137e28945178a43130a20745e188f10b1624a4653496b84560adc17249298b160e4c5618b01158229f43f487f30fd61fc45e390cf0e3e0abc0e7807b125228ac4b58c6b0ede1db411d84d906ea04a42884c6b978e0e4c1378ac1051e1dec3ba8bc509b21444094812b06ea0d1c107825092c3370c5e58bab18a60f24599902717020ef45b48e99145a29344ec898f146228cc4fa839307a62c045608bcf11b62f0c2c58961177e03f41b9837505de290652086a30d3e33aa520c6ed0bca073c26f8cea92c32eac46d8bc30b16314c1e48dc30c3e233c5e68bcb1666409c5c083bd16d23a6451a8a27141e28945178a43130a0e4c1378b0114f6290485f911b1056209446382c9101a2f1c87f90d7049a2582629cc6b179e314c84dc8e71f51314e6358bcf1b862f2c5d58c53177e21845188a3313ea28d45138a25103a2f0c478858b0d42103c8904c5398d62f3c88e8dc317962eac8928bcd081e239c5e1858b10c228d45188a27146628944fa8c53194f426c4124c5395862c0c53e87e90fd62f1c38f876d219e0abc3b784f509e6072c87490a9011e314c653511d9b862f2c5d58c6b179e44945e6840f11ce2f0c2c58861146a28c45138a33144a27d488e882510560c2c24381cb0dda1a8484d8bbea23b370c5e58bab10c228c451989f5146a289c512858b081e44745df86a122433d7437686450396121c1858ec1105944763f58bc70e3e1fa46e18bcb175621845188a3313ea28d45138a250b162b0c5818a7d219e0abc0e5848706160c64146882d0eea1ecc27a84f31aca023c6299120994f44741f842af95862c0c53e86ed0dde1a5434d8645178218ec653852d055e314c855492180b627bc490512598d6424a87bc0fd073e43dc2f051239c6a288a890c3f1057e44760b7801c9b772b0c5818a7d081a31541f08dba98d7370c5e58bab119e236c5e68bc310c228d45138a0f12ca2efc63590a78fd22034851ca67178d31ae8138b811b862f2c5d58861146228cc4fa858b04de2b0c58188c70d2a3d74376864b03962f046358319214e428c87e4965a04e2e046e18bcb17562f0c4308a31146627d451a8a27141e28945178a43130a162c1378ac3160229ec581911b118e1fa4412882b0f6a1ef43dd830b178a203462690c1178e2da486b8399223a0fe41a18345043625944f7892100b6197488fc1830ddd44765618a7d219e121c0ed81b70c3e17ea88dc6950d8a3d7488cc64b1781445e3848854a12f21342a788529b870f2c84b8dc310e944565128a2713ed44360dd848e9b8729f458183cb212e44345e68dc3177e2eac3c08bc7212622fc46087e90d2a3fa2889c0fd072e0dd479785e4937b28cc4de85109b872c0c53e90971b862f3c1e5910d1f5144463048876a21f13642fc510d881e227c450848909160b742aa819b00dd442e1e591098c1a21da6e1d09715862c0c6e1510791c24252882c78710f13ede7db837491ef23dc00450d1a1a21232881c6450c75440634a860092c325841888a3d12f943fe5168a4d131e28d45138a0f06ea1d6c07984d90bfd25863de8960a1fb0af418450bf8fd242fa865c31111f3016c47c897c9acb35941f749af945626ba84dc883178216a45618b0314fa1ecc84d82bd056e432c62e863b055e18f284dc3ef1892314a520c39307962f2c8138b81077a2da44318a2d149a263c51a8a27144a28bc5218a4104de2c0453d88cf11b62f345e187b5217e1fa445a909b104e209420184010b12016c48d8a3d12fa0c4487dc2eb05d20dc285fc8cf179a30cc85f50f987f202fc1a250f791620dca4d6ca3d135943d63d987b521e72f34878c40f113d43be2079083114543b60e58486a1d720343b750e983f607e41f750e78c8a1baa872c2d307dd438e40688c6a1c31fa446350df97962f0c35090dd9e2a21826dfc7e91b7d436e11d8374a1b3227c5e650d784961d5a86ac7b30e9d434e3f687ef19d701ec675843a9f0b2ccc8138b81073e1fac4318a35144e289443e8bcd081e12241858f85104d434685d83f0a1972b0c58190cb1106023c3638bc0a19f216c61290cd857e0fba865c6c32193220c5e050c786560fba862c3251791258648d8961197a086c0648346a18708141a150c1845a33827a8c3391ea142fe5618b0310fe2f0462690bd8d8a231a85dc1b5031e07a268bcd1710c142e66708b68a16f1e2443a50ad8f0e21d2813c3b1204e2f2c84b887516062b0c1d88da706620e2412d9027179642b45e7828d216b12242078fa990fa2f32504c8251f522822858c28d091d42b646a90b0a04f42b48138bbea16714a4255502795860ec419883891b4e045c53e8257184a409a858c8bf118215dc0e2808ea15f289c3f48a0f0eb542b61d883310712097c5e3823b10c228d45138a0f1bf62eaa78acf15145942ae1fb83ef03263152854c2f705fa121c2068c54a14f0e4c1cc8b69214b102424350a3969e09745e38869146a289c507823b214637dc5e750a3969e09745e38869146228cc4fa8a35144e283c11d90a5214637ec5df50a3860a0c0c85188c6a14b283c3ab50a38d762f0c3f48ac316061b3c366808f060622fc3628bc10d2a3d5432588cf179942863d9882c9c1f) (ReplayFast.packedGroup 6 0x2804518872f10c6081484f90b8944b2c0c53e8a23104e0c2c248819b187528361448443179e2b0c581843f0882409c0474703975627641e590ad178a0a245818a7d141a2f0c5078bcd081e43c443b88a121061c0c16e8490941f0a242219092941b43d42218bcf0fd610f45c08ac3160610fc220808f0ab210ac5808a7b158229f42c58a0f146628346fb8dfd09c613745df8825143e293452588b3144a1a9c62380a3185928962218bcf15862c0c21f8441011e21f44418bcd1782103c2958d9b213a42a2507ca2321ea20924ecc28908862f3c7c289d8940708ec6ac49d98512110c5e78dd11b762f2c5e48289141e110c5e78ac3160610fc220808f1756162c4308a2d149a276484d8a25140636fa512c861146a289c5128883104a2f043d98b338a561c7c40787a894070a245618b03087e11040478443179e283c6dd909b08e211ac3f48c6b0512110c5e78bcb17561b7421e8b8115862c0c21f8441011e0a4412c8c25177e185c3508a031e422cca612cac314fa309485150a987d61ec2851c88311562f047ae86c30a56440a84dc4d909ea2efc35085dea04f2c0c53e887d11062f345e087190f9e14ac3d788a5056e3172507c28908862f3c5078f8591ca3ea270ac52b0af1283e5e38dbb17960a2421e8b8108862f3c5618b03087e11040478559085609bc5808ac117922eac5078dd1a1362f0a507c7eb0b16218451a8a31144e28cc5128a0f149e20ac4128df711660b2412686a72131370e2d485f89b770a24221910699d70e5c6424cbd84560a9a64fc3cb215929063cf8640931f08ac3a4498585061dba494c18f0915246e3e887a90a8a1d1a451c1c107e10a261448bc9064a24a45818a7d197a2f34207848d0b1f227c6e888a08a0b1f2c3e6806e8513370c5e58bab0b1e0f2459983bd16d2409c5c08e99145a29344c78a35144e28945178a43130a0e4c282892904de2c0c53e828910fa2f34207891b178625940f28683091a228c18587b3104d259661d889e855f0adc1f742899b862f2c5d5858f07922ccc1de8b691d3228c451989f50a0a24a43f487eb178e1c7c65e8bcd055e0a6c144876e855f103c5818a7d091a0abc0f28c3b0f56228c15b9082855f12340e58b03178643442c5885b055d163e2828929148225945e18dc317961414494902717022c0c53e858f16d20e644318a35144e289464f8ceb06160c7c41387b310fa42a2675c505125242d264fc58f16d225945e18929160629f464f831f197a2f3420790830916228c0f28c3a997b21f42824c9f8a0a1fac5e3871f0fd2409c5c08dc317960e644318a2d149a263c5178a43130a24a42448e151b762efa2c7c9651786370c5e585051252409c5c08ac3160629f4204848909160c2c18c831f03ca077c0f3808f00de2ccc7c28861146a28b45138a4d144a263c4ec858f104e21f43d990d88b1f2f1c2c787e921ee147c5df86b909ea15e24b2c50512522594520cbc9064a42d2492c92500f525966e18bcb1756218451a8a27144a1414494858b12ca20ac18590b492cb370c5e58bab10c228d45138a250b1628c451989f50dba14144948b0314fa1fa43f58bc70e3e2594185831f105a1ecc3d4887d179a103c451848b0336151c62e868a92cb2b0c5818a7d0912123c207840d18aa072c5e682bf0dde0abc3258c4f178114165e78929204e2e046e18bcb12ca0f241de8b3316d23a645168a4d13b214145e18c5314822efa626c6b511812906790894b8d2a2302282cdc317962eac5e7896507922ccc1de8b69204e2e0474c8a3713f6252c5168a4d13b2263c5188a3313ea28d45138a0f144a28bc5218985072624a47bd8ac3160629f402683d304de2c04560891b17920c946268bbf01fa0dcc1ba82ef0476290428283f906860814150877f2145141624681cb118204cc34a85050bc9313646090650d9a327a48dcb33160229ec2c5882510561ecc16490fb062225f451e891b21e626fc65e49659252409c5c08dc3179633ac5b4839910c628bc51a8a2d1486289c5268985144a263c4b28bc318a62efc70a830b06320c7c8628b0314fa3dec41588270af61ecc62690a9a1de2f32626c7b315862c0c53e87b5178a42a40ef808f189a1afc46150a98e32122c1fc840d068601bc10290a9189a1b0438890a78aa21d3270acac3160629f4244848f07f2079c1a18b33009a081407e90db0539314e35d88c092cb370c5e59027170233ac5b4839910c628c451989f5125238543d9896517920c9424781cb0ffa230c42886950af61bb24b2cbab1b862f2c8138b811252314c2078bcd1c2a1ecc6758b690732218c5178a43130a0fe41a1820508162c0c53e840d00de1b7451a8a27141e25943da8bbf178a429c854c7190f5215143a64c538912122c18583250396314c5e44e159756370c5e59027170233ac5b4839910c628c451989f5146a289c51289291c2a36b45e44e158b163b6c412830b0fd2123c46181cb1c2933ae6e18bcb12522eac5618b03081230dc244848b036a0c2c192831903962f240478c5317861afc4604c538b16218451a8a31144e28cc51289f510561bb43f48695118525863a98370925324a45e488e5179a236484944c58a22144c24a84c485e70bcc17883709253409c5c08dc318a60f24599896112522efc84d80fd21bd329e26c8c6b8e3e1dd2494c9611b86))))) (q (q (q (ReplayFast.packedGroup 6 0x114140513d97f2192c5f6513b810201f436b5139837607a289bce0f00de44d6266874ca2670c041828202a263098c3ba512f857e14143d5512d8a0a1ea2895c08d0ade44a63d88ab30581449e2b9856f09554496020803d0bf9047e0e2811ea24315a42ce511d811615cc08d85fca23707040bb511581121b5a839c02d20e530660078719159e3062888c58b008a1442883cb6118163afc5c951038da215dc36b8089038a206c3b185fca1ff15dc40d90f781121b6287ac02d00560d92879c7270dab0cb442e46d18daa022c36850ef810e020c36c50df906e21043d450db9102436643e8ba8a1a71694392885ca1a3071408e50cf8bc243167978374a183071409050bf8e421db285dc36306d20cb4119404f8136013a60cc5a30e32132c29685d70f522acc32087d1183142e6005800d067542de00b82fd0582017c00850b5966e03f45c250a9803607fc29787b0a1471c94393801ca13f17540cf85d0a13b0cbc2d3885c959f0dfc3388acea137045c1c5508f90fe421e4408b9aa0eb0c9c16e82d10f5541c64d3864b1455408624d84c715b52b2e00b832f159539b63c9876e9b5f0cec01e803f071d2b9e035817695c700b4015836895bf010401f877495b71ea455987e695af1d34557c1f3155d2b4e10a8ccc959f18a433a8ab300dd2b2e0708ac786ca0d8c16f82329587168c29685250c522afe26885d095771c642d184cb156f14b42554ab38f520b5c3d84aaf85a608c2555cc270e3213348104aa784261cba552d11510592a764738e6c94b3234c888401d952a0072526ca811499290e53e8a42947b29c451e4a3b953a28ea515ca891455289e54c8a2694332a8450c49fb94f227ea4f7ca6d13dd279e53289e693cb2a444f249e1951a27824e4ca69139126a653a89a8934f2a144d34a55887a36ba047ca61011d269653089a49337297c4cd403b805200ea018ca570061260600f8980809f00a4027404d80520132024c0930091011e04980468097024c025404980660122023c033008d012e019804a811f29640474015802a023a009c013011d0046008808e803b2b6c00e4a4d958e0072521cac3003928f655b801c94772b8c00e4a2b959e0072513cadf00392866573801c93f72afc00e49ef956600724f3caab0039279656b801c93c32b4c00e49c9955e00724d4cabb0039269e565801c934b2a9c00e499b954a0072042c0850039020e041801c8083010400e403f807e007201dc03b003900c6018801c9303295400e4087810e007201ec03d0039016e4d2805a801326940044967934a260203dc9ef00f524064f78900923f286448f49039432240a47fca1911fd23ee51588fa92c728ac4b149439456250a49eca2b1279245e5158916927728f449d495f9476259a499ca43126502a652180a892bb290c4f3495b9486266a498ca4d1261248e5268922929b29344f2492d934e24b249bc9a71299125e4fd8496925727ec495493593f627822a0ca270a8107be51381ee8a8327242a044979352125a0f7c95f03dd24ce4ae81ee9263256c0f740a9926602a2496c937015124ae49a80a8924724c4054407b925a01ea48fc92b00f5016e491805a923b247402d4903923e016a004c90300112406480800891ff23fc00448fb91f60022659c7271965409e3f590d2992b00d464a4c2d806e30b22c7c09d0b1d3ff602090869cd301047344e5d91ca397248dc71912353e260fb8ffc9e1b23247864db188a636c27c2c333211d3aa61d990749b530cac6d44e718e4639c269fc3931d5132d61cc8d3e995f010465a4105806a0412189c097062513b638f8cae83a702540e940d38046034a06ac02301a90c4604b83108433009410c421b804a086a083c035020d094601b8250849f00dc1274253806e094a274c03909d113ae01c84ec898700e42754027804e130a260c0270981163604c858c99631c8c658404980420122023c021008d012e010804a81a3008c0684e7b91c243c273bc3c119c1399e1de90c099af238466b4e65814241c270ec60d1f11382e3bb8e0a9c37010470e4dd1805e399a6dfc02f1cc936ee01e8e768b3b02842ce44ff808213fa27bc04109ed13ee02084fa89fb010427e44f9808213e2269c02f09a5013e01d804e8b3f02842cf45978142165a2cdc0a10b351666050859881d700ac07540ef805603ba076c02b01d903c601580f0864f027c193404d807601320f4c09d03d132b60208cac823700f408d411d807a047208fc03d023d09a601f8268824300f409044cf805e133a11cc02d047109b601f826c84d700fc13544d5805e1352268c02f09a1135e01784d6846f00b411b4233805a08ca11ac02d046908c60168230989f027485d4c47805e39ea612c331212129ee38c87d10e9128c64728a30949714ac31d4a338a561eba507c40f1dd11c0e27a877485131c0c1448443179e2b0c581843f0882023c5078bcd15862c0c53e888317821c7c407852b0f521ec46598c3b07d6313c33c864093b30f2c85b47038e0627641448a3308be283c79f8bcc94671c0c19289d9160629f45078bcd1463103c2c78490944b07842484a0d8aee15a44294a01909a15ac42a47038512110c5e789d9160629f4381845f11062f0443e8e1b17991c0e5e38bc90e062f2c1448443179e1fac4ec8a0f179a103c5068bc521ea227c4508a251466) (ReplayFast.packedGroup 6 0x1d3438b8790a51b19cc761928ca57f19cc93952bd8b4619cc2e952bb8f76209295cc5450c814ade267874c9d0b0e8474252b58b42168c8a951c5a38a2c12959c09710554ac67aa8baea55f02648a452ad9a3e26e2955c4d90bbd4aa68bd8fdb0dd94a9e2f289df254b38cc93c52a38b161fac41244eb808a13aa7c3c1130c1a3e1a275d1e50a2212bc27552a1839e249a94fc4d909554a1e943863aa53b1f1c3a3529b8e9a4a6655787aea52f196494ac0cf0b751cce2c5804f0c2e1ccc37652938b620cd442e52918eee1c5c3ec8748a2c71bac37381a703a616248b1528f8b163d540c386eca51b0e8c8ec917707f23b02945c71f0b4619cc42e863b066a0ccc2968adea5130114287528783821902942c33325071c9c42e528184ce1dd293fc191015a03aa93ec1910bad49ee2c5882510560b241885279807200cc8bf8abca4ef23945c652758c8a49ce3e788a4a4e347546144d5b8b52044c6ad8600a4df1364288526d89b2144457e4d5b894215b402784f902260ecc0a684711ab549ae10383469d4f0ff4753526984ea1d6a933c0470a214996645875a9ab716a4089838b071e3e1419a82671b5e485c2798d5aa3db0e8c4328c9723d948e61d19238a38345248e044338fe64642218c433086230a2931c2471ab149865798011002a004c4f7525f9eaa304288cc657223149762d085d4a4b72f1c3f58bc8a4b30bac13f52578afe137c28849eb835e06a409946638cc6240c4f5525599b20d12929c013139149460098a26996b32d453751b98cb646e2010c6070041493e05285e0a49b1e0c680524b817e174a011c9551852074c2bf86ec8043044c1c58d6b071e0ccc19a85d1093200fa000c0230042000409852498a86165a923cac123022aa2922c8651639490e0898152a483144c57e523f9316372c098523d840e3112053c0a70bc148ee26585d0a47333648d7521ba4360f4c86d52378ac2177a91ac7bf188948a64929229185148ce5ba87eb16e548163229204a463228444f87e518b948be4928c2923aa39fc2dc84bf096e246406288f6a45b12f4287522b924a30a48ea8e7f0196030c914c919096623da913c6a10bc1487e38c921ea437486c912c885182d488e8ea8e928dcb262c6e58d39131238cc0668045097a320c3728e54a44307e4160521ba2e2221490d4fd58c8a3f5290fc7cf0e9148764ea85baa4372c9c550908ca4330ccc19a8a18a42f16a490a82650c021b0c8f4521584ca13d48f45213897a16f2908c093012e0a02907c2ed05e209e2905c865145e349c905520d924a30a448c91d5097e16fa905c9251fea30a448c91d5096623ec904c0c71cfd12ce25985b8a2db0dcc179916d0209481e256874ca40b0fe4450520393e63d52900caf715d6387458351ff897a1cd28fcc89f113a47e421086451316317469c800b001a003c5408a71076a21dc3068a6513f603347f551fd9caa27ea8fdc7190e9947e644f889d07f21084488834518ba03348fbca811bae29928fac7cf151947ce3e7889ca3e3209c412830d229147be39382b50f5547b61fe80cf068947ae0dd848ca3d30054008803ea36b1d2c3a381f12369478638b87c723c1479e38c87d30e9947960228512a3c71c5c8f0c7770e91477e3e78c02a3bb1edc2c48824a3b71f3c58951d9842a354a8bbc2150e69422e450889d211618f2846d16f0cee19e48bb50538ce622743e786731142227417185a3202e4234829819d00de328c32080ad2235414e17185a30ce6405c2eb855309a201bc24d9052a2bf193c8af51d78f9e1d328eac6590caa312a8d7c3a3235d44261da9108a3a7348c1a34d2d9a5a16fa697c0cd1a5e3a4a6ebc60d1bad47463238c82a39f0ba449251cd8f663b6a8e5c68718751f0e3e1805b142d472658a8ad5124d471e10a8f539ba637643988f53068d47162d086072387044c2fd51c183a61bba8dfc245048230aa8dec925135546ee32491b98b0a1b9a8dbc74b0e8e46d61708230a36739cc2cb51b182260e2a8d7c3fb04220d0a129c28104fe07b412951ad936626aa735c7cf1cd6421444e4e6b8fca1c6444f82df05aa1d343d587af099615c47354e219c4216e262fcc5f145946ae38c87cf113a227c3a385512353068434551a784d2006c0f88cb6a34b033432385baa34710bc64051a1879a21ea8cfc42f06e546762ba84f6a3373c845c651998e2e1de43b651978b4a132c25551958e2e1d1a8c9c5670b2d4646186882aa31f0e8c432518d95322c7c8bc4b0b950a2c2c8bc8bea91ff034c47f893e91f323e4189518b8efa21d28c4c613230f0eec43b518581e60e2a8c1c15f188946063098dd6a2ff162c288517d95422c9c8bc517b813202543765179a2de1a1c3429177987645d66a0889ea2e72c2c00a80110026269a004c027001226c28b8c885110e2fb28b7c89d1142108c61d516d92863fd28b5c61910ed45a6199826aa2cf1ecc44e516583a6458e4818958a2c319548afc4bf0b7145765b6869716d5456e4329159a2b20e741d18b62a2b32d1c1cc8b48a2af22144418b9aa2a7454c8aa8be10d562f4a8aac69b0d422f428a9cbf917be1a5c5f6515185621eb28a7c4990bf9453636686cf0029452e15f90aaa29316242c18926a28f03a420e8362a28b03f42f25143a2862d241d38b2ca2870e7c1ce8b28a28307040bc513f874e)) (q (ReplayFast.packedGroup 6 0x27dc5118f55104a1a5435093878fd222f45505375801e0034005937514764e8c9c353a58892252a9d1c33127194e863da801ca73f0ed41988a7510ea23549c84f4b801e0034005878913923d2c53c539d897e12dc622538780160034007937514764e1c9cdc8d5273321f455053978f661ed49cac74d15194e1e005800d001e4dd451d938727274e3c5365391910a2a829c7c32b271b220453a538b801e003400589d113ba3d342dc84bd151a1de43c389e51392138c74782470d2a3bec3ad53879512216c80b8a7d00160034007937514764e1c538865715020cf419d83db10fa2a84460938b0d2a0f3463f89e6a71729c442d901714fa2a0401580290016230445f8695218215dc63f8a65029a076c9c4c815011d4e1e5388657150200ac014800f001a002c9c289ef067621f45508443118222fc34a90c10aee31fc53283cd029a12240ed82fb011d4e161e08ae2a6eb4dd4470936ca6eb4dd49c1caa127030cc49bfc88514e94df64079128a6f715bc3205379805600a40ed810f02994dd642d901711924dd47e683b5089233bc45f85770c324ddc087813d011e0bec2475377805600a41c7814d060a076c047537591924db69b988a0869b42e41a6936ca6e70034005841f081e0cea9b8c815117d4dbe42d860520c54db685c841f15c54dae07e8373132e24d47905369901a2a429b3c3c7083e4d9657188a1122231729b1c7d30fa201ba9b0c0e706c54d7e2f19023a0461d629aec4e509ce30aa9adc425084e01ba663c89f113a10942138cc69c47227c44e87490342388a9acd0530ce6228444e84170832154c0375357819a349c2de535582da19029a9c0cd13aa16f29a8c69f22894d3e07e8b4498d331a44c8534d87e20b541fb534b8702091c4fe8cc9187e1d5c1ba8371269306bc8135347904a4d166888862a68708b43a4530b90ae4c2c39653419ba6288299fc5a325de19a493f863d1586190297ac67d113a228417192f500de153c23a8714a5eb06640ce92f4a67b114c1f7533b985e221c5ce5339845a1f4c3e8836106ca0674037533791024cd66178b9ca6672c3c00980111455310e1078c42a663176c3ac823b07120e3422d811c9c8f1c7c723532f875e0e22996c03918964c72995c6030ba14ca673485f8a64f0ffc328921ca64b0efc670532391aa375a990c8db18a54c7e0de811aa63b157c0d98c28a6370dcc1778374a633097c1dc82a2a62f03041a2524d91d649326cfc5d30baa06846cf512990b244a298ac013002a00f2989c1e702ad47661d191d8a62300ac01785d8a61f17f42b98e1aa61b183c677530b895a1742920c09901264902984c0ab01d54c1e1918850a49708549258346992f033474c8c9706894c164768876a607033409853019b7621722a0c5870a814bfe4769180a5fb24dc4f152fb8f6a20b297cc8ed19dd4bde3da882498bf317c43152f591be19f42ec87150e1e15a42a58598a5e741842ea867b25e3126426852ef8b4619a42e952ed87f20d0a542d2d5114219b454252eb89424ba62b684f6a5cf1c3c38a85690b314b568b7868325a94b9635e86b923d14b8e8068824a5c300cc01b8ad1042a09f2959c09925654b7e04e80a10a021c426c9c7e31b254b76908821516214b6e0f383b309152a7654e892b8e3224aa969d2d3013a02841bf8714a5b3079c3058f46a5af288441252d5a2de25942109082925700b401791d682bf031c0af892aa5a702740508712a5a300e401a85e2953b33b42118a9ca59f1df443c52a18b163d548dc86ed0cba4a82966d10f0a214b2e1208756a58b1744946c49b24731514268521987aa22145bd51ed8c7a470693f85d687ab0f4c86d83d4a14f2f3c6adc4bd1779285690c885c87ab221490d8c1711c20f524adc4e30a110f5e956850887ab221460b8b61164a2b9454f8bf9243630541d1928d179e463c5178a35145a28dc91c91ed1ba637644b989f907aa300c10a91d9068e0f5c06680c7198a1cbc39888e50a7a12dc2db8c11123a240c48b88fb12b201244988281047a208c8e087338dce06ac37743d5910a305c90d88e507a90f6638c90a725890f564428c17251a1ccc34a872917f22d8460a918f145a30fc51a900d145e256c6938bcf23da48e41d18b27164a2b9454f8aa124360f4c60883d90c8a22548b885bb1d1616e462e80bf168a12b438c91e7040a2abc6a987ab0f5e0f543f492c9124228543e291f10d4606c45ef83731ab62e4a964c5890a7a2092963c58b1779481e102920687b32d8460886950e5247b491c8c17164e2c945728a9f154245c43e7871924e60fe46a085310a4a24843d787a90c7e285415487e902b21f141ec81b323e11cce442921b11ca1cca962c7190e9a1d2441b8c27099d1cce5fc8b61182a2f3c8c78a3713f22c9c55083d318221ccc96286450c8e49cc5f68897084235042d487190a4a1ebc3d4863b0c820c040e086c300260b02962cf5517791cce6088bf916c230545e7918f145a28bc6ec8a3713f24b145a28d1f23da48e45928a9f17be178407991630c8a49cc23b873317794b1674283f924ea3a2a961c4db0bbd4a364428c1516c20e8c4318a2f1bb2374c60b92c3251923fe92788fea58722145b091710746218c5178dd9164e2a8495f86730b460fe46a08345099a02fc2eb528d980608541a380bf22e2168c94652c18e9e) (q (ReplayFast.packedGroup 6 0x3c006800b15020d3481f939f14fa4e2c4f781dd13ce03341be8a8d26a62a5447492fd10ea29e425e85bd13ae26341e593b9068d4bf6066800f001a002c3be878913ca29e44e48215276a0d1a1bec00d0016003c9c589ef069a4e7c53e81dd13ce0334540837d147640fc42c802f005a1d2c3bc878714f227944e4804509c64ed474283ff13520cc453880fd1d664bf409853b589c6011406689891306262c7198d1f1a72372c2888e8f0b7639542bd86950c8a072c388886b0e194d4e006800b001e4e2c4f7834d273e29f40ee89e7207e4d4c005800d001e0df451d87b5271627bc1a6939f14fa07744f380cd207e4ed454888ed1b1e272410a8a79068e12f44c48c8722ed48fe91f8346a76b002c007800d06fa28ec9c589ef07fe26a41988a71069a23b41fc87b5207e297c52b887d26962a845348ead08860f2c36086bf09120c6404753af801e00340059353a6a64e8e25e89fa83bb0f341a68615001600ac0148cc102ae054c55081dd270204829cfc85b0c1e418a9c9c76d271f1dcc4088268a717002c006800f06fa4e3c51d538591822a8281fc00b001a003c1be8a3b27260e4c1a6802b005240fc5328615262540fe005800d001e0df451d8e1f872e4e8c51e437d869a216c007800d0016237c1be9017113a228453e87b307f2387c43b861513ce29e481f8a3d065227bc0669385074229a48568a8d270f12f447a5385a6a64dd625e91f4a07f22841b593729c3f0ed41a688df26da0df6007800d001627ec1a6867d14fa2a0446f800b001e003433689a726ea4e1454683930c8a12f42dc89cd187e347c70f88730c2a1bc44f3837d0d562a84460842b06f632145384e1f95020d3433e8a7d00164dd49c28a8d0c8a00ac0148871207e1a5437a8e1f14ca0eec860814ea07f4dd43228a81069a19f453e88df0016003c006866d134e4e145469387152240fc55086ab1c3e4e2a9c3c4bd0b72273466484e31e521d543559386a70b21649cf537595020d3433e8a7d0016003c006866d134e191446f885900ce00b443b86150de2279c53c936b10ea387c35593851541387e25e85b913a638cc4b98c87139a347c007800d00163ca47908a91147a1e043be8329139200744f7804523ca0e8410a917710460a021a6d3b515022a24005800d001e387c51d93af26ea191442c834d14fa4f0400e8a791eaa27d44e893c5273e4ecc54653c590b241cc6418a8ca7873cdc4fd53c194fa4ebc42c88dd10ea4e7c54693b314f10d361a68aa1001600340078e1f14764ef49ba53bf8f921ea29daca81069a2a84005800d001e387c51d9375276a4ef633993bb9106269a1bec00f001a002c7908e8f0bbe28f454884d906f94ed654493af0c8a2164017800f001a002c0168a7d276a237444a801d0e9a2a3453c93b7897a38847aa53b5951229f41c993af0c8a2164007800d00160f344f393b510e241cc54693b7078227bc19d8d2f07724ee610a89c8a76f003c006800b06560cc44f78c7f14e14ed65448a7d275e2164007800d001621cc9cf8a8d13f64ece007800d00163ca425e8a910b721df4693920300394e7e0078067005a1ca48fa92b6a6d72a343e792b6a6cf12f410a8fca869b2a04544800b001a003c70f8a3b275e4dd4322834d06560cc44f78a7126ce4dac53e8c7f27170f34532536ba6ce0e4c540834d066229c4005800d001e387c51d939f11922a249d7885b10b2418c309887114f2279c07e8f2113c626641ba8373047610ac45f87e90aee13dc3b98fe913c94d9e540834d066229c49ba800b001a003c70f8a3b273e0cac4f788c915124ebc43b936713ca4dac3098a7913ce138c747839701fa278c4cc8373085622fc3f48fe6a6d7018c033868b0d921b2c315808f08aa22fc207830107e54d9e005800d001e387c51d88c910ee21d45409375273e0d3419890c114e20cac4f78a89275e191401580290efa1e0400e8a791392162c9b38a7d0c324e2c0a689f503961ba29b3c3951192003c006800b0c26279c07e8f2113c626641b9936588563c421a6c00b001a003c70f8a3b11920d3445f880d26c90df642c837d10e21dca9b2c00b001a003c70f8a3b11920d3445f87e915022a249d789e51fd229e21a6ca81001600340078e1f14764e7c4648a89275e019421581c72766023c369845914e242e41a6936726ca279c1c9936aa76722ec42c800d22554ec6409808ea75f1a543508aa1273f23249c2c8c10886112485c834d2709387e5448a811c3e1a54350939f154140de3f49036a73f003c006800b11023ab44d44f8d9f1a224a756c4432089387e5408a8926ea1914031806711121a3c42d869320c6003c005800d0c26279c7568a791c3e27942718029005a4e7c538914513be322c3ac823b048e29a49d3c3cb0545387e9cc885b10b2018c007800b101a1db427b808b0d9215b44638e1f0c853ab653c93a7151a222442c8065001e0034033800b10d63ab43be801d0fce1ed42c593af1eaa27dc806882510fa22043f487ab154226a41f388bea75f1a543508ee715413ab65468a79001e003400589e509c64ebc3c4801d0f6a162c43e8aa11e6a1a5445e87e91d594ebe3c693991a8e1b2436593ad811e4eae40593a9889622fa9d3c859005e003c006800b005a1d2c3a687790f0e1e0c43587b313ca272400e84e3008a162c2888e331e72) (ReplayFast.packedGroup 6 0x216c9de85d688c7118c7bfd0b91b5920d62318f7f154241cc85c88bf1182202c4048835221a023a85cc443089242e2839cf7f154216d4839806300ce3b9444e9373279611247e688bf278a202c34586cb011d41ce8398859005e00b43a68a8d1efe2a84006800b001e118c4f781dd144e01940318a3b23fa0e8c1cc8a69147a0c941988449085212228fec00f001a002c0ee8a2714be295c014801f005a219c5178a351ba637646458343068a08541078217018e033c5348325275a1dfc14e8a7913ca08ec25e87590e5a137491a50739efe2a84006800b001e118c4f783f9113e28ec1ff89a90886419445f88c1091620240dd808e9eff003c006800b03ba289c23189ef10b20194014802d27a228bc51a8dd3191641cc1d1839914d228f419293ad0efe0cc414e878514f2279411d825b151a12f43ab82c11efe1cb2839c00d0016003c9e88a35191628bc6e9885900ca00a4016907323fa1e14192877f151a0a7453c89e5047612f43ab872d0fd21ecc3d582fd05820cc413651fd801a002c007846313de4f445178dd910b200bc01689c923fa0fe41a18215273547f6006800b001e118c4f793d1145e41cc4e493d5146e372c24881cb2436279c06691fca4370034005800f08c627bc0ee93d1145e41cc4e493d5091212440dc842b145a30fc45485b510b200ac01481e7243626a4198843f14e209a40478371048e0dcc54880f3100a054c3ba84f50c2d4f566ec800f001a002c42c802f005a210c3a68a8d042a0d0c1fc889f27a721f451d5073801a002c007846313de4f445168c3f146a25cc5178dd910b241cc54693ad139208541a1834707f2033453293d3061609e411d800f001a002c4e488a910b2486c4d4833114e2091c67f8a90a7a7003c006800b275a272445488590912124421581db243626a4198843f14e2023c1348371048e2a44402876ea75b00a401693aca7a3003c006800b03ba218451353cf842a3bbe7778862a79b071c0e083f2a797018c0338c9b27921b2434553c98d7e326a9e3c1c302994f1645f88c1101620249e0c6c1011d4ee668f93b58d2a17829b5c85b005e00ac007800d0016175c339867d134e1a6c544446388c64dac55053ad864a0a9a9cdca8d27171f1c3a6536b86564dfa7a5c5e11501118e2318d510d9a1b3c9d644639aa22a047a5832914e22b8c0158029001643049b5936f14ca053423188bf10162024047536f801e003400581dd144e03f41cf8fc6a6d71a54540800f001a002c0ee8a27005600a40dd814d13ce3c8407e839f1f9d3d2e1948a71065629d4215842f1b5a2a820eec1dd14da3d2c571832b14ea003c006800b083e4bf64408a3aa40b18247ebc8ed1bb53d2e0ee83c114d923d61238371132226546e989731c66322c396827f0a261d5c3d9830b0af63f5a1a6cf390a250776005800d001e0d3451d88e103b91b9610a86e5068d0776005800d001e0d3451d81dd26de29f442c88f520e621cc43a8a8d0c1a0e4c53c89e7097a03347a592fd079629a247ac00b001a003c1a68a3b03ba4dbc42c8067005a4dac53c800b001a003c1a68a3b03ba4dbc53e85db097a47dc066920507260e8443b8a690c121e24544801d2716191444e87b311e94e2e2c585bf13a6349c71989f30a2604b437753538d2a490e7e68aa0a40b29e40ee936f14fa176c8fb80cd097a002c006800f069a28ec530806300ce3d2c662821514d20f2c43b86090e5a1ecc44e889f0d164dcc1b591f8a3a7003c006800b0f1244767b989c89e9728145038d39131a0d1490285be921b0f3c43b434d801e003400589fb273607749b78a7d223a2a3425e93b5121a0d342ed800f001a002c43b8f4b23ee0f2c06689c92486085444891d30e693d2e0ee936f14fa447454684bd121a0d34007800d00163d2c00e87b526a61e044e49051842a41448bb5353801e0034005801d03ba4dbc53e911d151a12f41a6878d147e0f3c50289e71a7203349c5511da76a0d343bc9353151223b40ee885b001e33bc6eb911d0bf617e46dd808b09f1447642d800f0016447435e84f91b7617f2994c85b0d764ca29a9c00f001a002c1a68783003a1de44f28859005a019c0ee936f256e1ecc2c593b9104a4d4c3f588d515414ee6007800d00160d343c1801d03ba4dbc53e8657145227e44408f5510fa26a434a8ead15414ed6486834d03ba4dbc53e800f001a002c435860d0c1229e44f38a89019a195c9218a8d0ef21e0c4f2801d0b164d4c511939f93a216ea9a9c859001e00b403381dd26de4adc3d988250fd21fac55088bd117e1b3c366844b011d490e007800d001612f42df89d313ae321c4c68347042a29a43c48a3f003924364868393273621da70fc02b0052490a486c1dd001e0034005890c869b0774007800d00160d341c98879121b183470f89e6869b21648398a8d03ba4dbc53e8a79097a0d344c4898b190e34e4486935314d24e2c43c86090b7e195c544538b83ba4dbc53e885b001e003400583cf077216fc32286510cae269c54486b10c7a182498f85faa6a721648398a8d03ba4dbc53e92fd94f240fe25e8f72921b07749b7890d14f90d360ee936f14fa0d34486c0cd14ca18341bec3cd10f10d3642c9073151a07749b78a7d097a00a4007800d001600b41a3821514d2360c1e582a715120c2c1928657003a16fc3da890c83bb)))) (q (q (ReplayFast.packedGroup 6 0x3c51d93dd151221f455081dd144e118c00e888113520cac4f7833114e20e6441a8a2f1b0a47f49ea88930802100c5168c3f146a403452b801f0fd220544098827104a023c87d81a5255d4f76007800d001628ec44089a910fa21fc5509383134d4f6e12e831906114e26388830b0af620b29c1c44302c7236c62640a9801e00340058163147a0cc453a80a925f93a8654083858d2e3d52054c00f001a002c0ee8a27015221a45168d1f02c628f41948ea1119e3f3485c8695070a22fc54085770bc203cc07b8a6507664dda750c00b001e00340b193831479306e9c88a74870b002c007800d02c628f41988a752722002c007800d02c628f419488cf21721b3c3669389117d06b647388a082bf221c4d340a98016003c0068163147a02a4530806300ca019c198839303ba289c19489ef074a29949bc8c1b14ea216c015802910c20e145178a2d146e2a246938d1f0c16079c3088a81029a29f40798c6502be06b42f0438594c2018c03280670016003c0068163147a0cc41c981dd144e0ca44f783a514ca4de460d83a314d2216c0158029005a21845168d1f1d4205340798113070a0e0c540829d0bc20c6434a86970d42023c4d38aa10c8615c44634ea1946e27e45178d2701520e4c006800f0016058c51e81dd144e0ca44f783a514ca4de41d18a6908c6007442d802f0056072c09e86fd011e3a8452185d70c8a46f653c858b0ddd3a86530806300ca019c005800f001a058c51e833107260774513832913de0e9453293791836216c63286450c8e269c9bd863c8dfb096c222838e81532984031806500ce002c007800d02c628f4198839303ba289c19489ef074a29949bc8c1b14ea216c017802b005217540a98e1f14fa03cc54080c710c228bc5168a371a4e02a468f815f0b76029c0d6c9a70c8a3a820b1c00f001a002c0ee8a2706d6058c1c9839914da0cac5718a7526e64bf20b1c85b001e0034005816301fe03d45268a65035a290c3039062835b058c07a8a650016003c00680ff149a029407981ad005600a437e860b129f079c0a746fd801e003400581dd144e0dac5448e7f0c8a195c9b68a3a835b003c006800b03ba289c0b180a510b200bc01686fd106a2a245178d271cfe16f432b8a3b14f2060625e91d71519058e0d68a89237a20d4007800d001628b461f83730856347c5178dd91a4e28e40d68a89246a29f49ed8aa1085e10dc4d4832b13de031c49685bd068e0d140c082cb07f2319452f800f001a007c00586450a762464450894f147619440b153db9182314c34a8f4aa46b003c006800b10b600bc01585d70cd219f44d3887f147506b6007800d001606b441a8a2d187e0dcc91a89fb001e003400581dd144e118c00e8835145e349c2c593db14fa12f480185bd0c8a195c0638a3b1c1a29b29edc42b106a28dc4fc885b005e00ac2eb86450dce1a5446088af154148d6007800d0016118c00e8a790b162164017802d151a1d343d9842b001e003400581dd144e118c00e93470fd222fc4568aa0a37b48d446d8aa0835b4f7453e800f001a002c91a8aa127b64f7c9ee8a7d001e00340058835145a30fc98d8373146e27e45178d27000a118c00e8a5f14ae16e40d686e70dd63d542c18589035246f401353db801e00340058835145a30fc1b993dd14fa10ac98d8a35201a28bc6c28d27246a2a84231801d10b200bc0168695118e1fa49f085bb035a0314546874d0f66209c9ed82c7119e224c51d53e1801e003400593df8cae4f7a0d6c00f001a002c41a8a2d187e4c6c1b99235035a2a829eec00f001a002c41a8a2d187e4c6c1b992351542216c017802b20c6175c322870115124f7454681ad835a4f7e4678a3a835b003c006800b08c6007441a8a3713f228bc6c28dd31472297c52b801f27aa224c440872f13520b2c19589ef08060d049ed892d0dce06b48a453dd90b6418c017802b0bae1c045448645106a28dc4fc8a2f1b0a003c006800b08c6007442c8a5f14ae007c016874d0f66225451d8893110226a419589ef0802100c9ed86e70dd606a48a453db8856003c006800b08c600740ee8a2714ae007c34a81b3118e4abc3f493468dfb216c0158029001e003400580f301fe03d45268a650c1617ec37e814ea46b48d4544800f001a002c47393d2a7b3182c2fd53d7989606c461453d5801e00340058463003a21649cbc02f005a4e5a91ac8a906d6118c007800d0016077451386dd11e24dcc91a839307322b8c536523583ba22a423186dd11e2003c006800b003a216c017802b106a28dc4fc92351486175c9b58645278b3d544fd5235801e003400581dd144e20d45178d2706d622a423186dd11e24dcc9e285bd1cfe191491a93cba4e62a329e2c0c701864e6e5368a6526df0efc5715235801e003400593a288c7003c006800b08c648d44728a3aa46b4e6446c8462a4370af43d551fd90b63dfe007800d0016191432b901714850dee007800d001622f445f81c708560dec85c844b14e20efc04789e70d9a4dbc5404463801e003400591fd1542118c7bf8329077e29c44f387fd117a22fc0e3842b08964dbc04786cd14993dfe8fe8f7f154147f6007800d001621f44428a3b13521f24878507383a21bba41ac00f001a002c0ee8865144d118e007800d0016118c55093d3001a003c00588351486118c550802f0056) (ReplayFast.packedGroup 6 0x47f4542c6951f992516005800f001a02a49c08a3c8de3216c80b8a7d27a228bc6ec800f001a002c0ee8a27015228f419489ef066229d48fe83a5019a0d141fc88a106f7233c9c84181801e003400581dd144e02a451e832913de47f491a8a7d03021bc445083f906f6279c41ac3a5192d0dee005800f001a02a451e91fd03021bc444e87b327a228b468f8a35201a118c00e802b00520ecc96c81e71502053407983830bc2123c34a93888303002c007800d015228f4378818114ca00ac014837b01e60ecc0f3814c8de3239c8fe437b8016003c00680a9147a4f440c08a65145a347c005800f001a47f433689a7005600a41d992d903ce2a040a681570bc20e0c37886ab2709060691a8a7d001e003400581dd144e02a451e832913de0e9406688691c4a381a054d1fd001e0034005885b14c20dac8738835145e28b46938c3f06f62a141b980f326e606045268601128a2a840548ae3246a4db453e89e7024a06b4703c6450b752b8e007800d0016439c41a8a2d187e2a141b98a6123fa0dec079885b030229343008945154202a40d384d915c60dc468d8a351c66118c00e8a8914ae46f4094917f14f125164678e6881530dec007800d0016439c41a8a2d187e2a141b980f30302293451b89f91a36118c00e894514ca4db45448a7914ae162c77980a894af1fc4703494586f6003c006800b21ce20d45168c3f150a0dcc079885b0302293430084d923fa0dac9b98a351c6628bc6938123128a48d44738a7d113e228453c86452736049c9ba850e928b0dec007800d001607748738835145a30fc542837301e6216c0c08a4d0bf628dc4fc91fd08c600745448a790c3e162c9b586ec81530dec007800d0016439c41a8a2d187e2a141b980f30302293451a900d0152118c00e8a5f14ae2994082916d26da25145448a79123e162c840d0fb1055060657191fd06d60034007800b26e6439c41a8a2d187e2a141b980f306e20dec68d8463003a040407e8a6526de4f7c5509081030246f65328a5f14ae00ac01481cb1fb6053412183c914d142063f886af116506061bd800d001e002c8fe836b26e6439c41a8a2d187e2a141b980fd14ca4dbc9ef8aa113de04045718a3713f2347c68d8a2f1a4e374c42d8a5f14ae007c0c08645202e22944508a7d0f66239c5449081245e1a84396872f116616dc10b82f324190606006800f0016077451391bd14fa400c0c089faa7bf47f446790b9118106068fe8859005e00b40c051bd801e003400590e7106a28dc4fc8463003a48d48de4ae3a1ce20d45178d2715c606140c6818927be4e6a8ded1bd15114e6e2dd8a7c9d43239c7744ae3a3fa0dac006800f00164dcc8738835146e372c5178dd91d424f7c53e939b068a29b457183bd077e27244f38135008a29e29cdc0cf01964e6a9efc00f001a002c8738835146e27e4231801d10b600bc01585d7246a191454486ef27b3162c4fd4ea1801e003400590e7106a28dc4fc8a2f1a4e47f4231801d10b600bc0158187030616ec52190630bae48d43398a89134e074453286071d4229e29eac5350a6e16e29e5c18d031216ea9b6c85b27b12a161bd91fd08562a147ca8aa0a45f4f2c8fe4a85801e003400581dd144e10bc4d4832b13de47f41b59373086e10d48738835146a40345178d271ba6118c00e885b14be295c00f8883115a22bc4d38a85202e2284452927314fa239c3d98a8d245e2a22542c00f001a002c0ee8a2721ce20d451b89f923fa118c00e8a5f14ae19143368673151229f437386eb1cfe3a2c2c180cf1fb50dee007800d0016439c41a8a3713f228b468f8d1b145e349c8fe8463003a216452f8a570d2a0dec5508a8511ce2a249b68645112a4f743738f550f521ebc2c187e90aee0c0445988831036023c21a8437134e1d443638ff50ce62a046718a7d0bbe16e424a84c2a45f1cbc4128217041e160c917536d801e003400590e7106a47f41b5937324e62a3445287b310b6405c53e8a2f1ba63a444fd4a8586d647f49b693d523fa226c322800f001a002c0ee8a270d2a118c00e90e7106a28b468d837b15421f3c54687b3146e27e461f8a2f1a4e374c5308a5f14ae007c9ef837306e222cc44288830fe61fc439789a9134e2a140f6832b0ce62a244f78a7d0dd6085c0d3922ea7bf0dec55088ad001a002c007837b154210bc4d4832b13de10ac8fe8463003a077451390e7106a4f543e78a8d0f6628d4806836b14c2018c413888306164f3c542848927be29a41e49138a7ab0dac8fe9373113d0dee873837b0f664f529f1c3e105814f76007806727b94f561b593d4a7c3053453253dd8ade18a429753d5a3fa4dcc63850e786d647f4007800d001607745138393073229b49b98ae286f70dac9ea90e7117647f485c937306f62b8a873d3d5001e00340058835146e27e45168d1f187e28d4645900d0d2a0dac8fe8463003a22fc3f48827061643ec9ee8a8926e64f7c45081cb21cd4f7e8fe937309194f762bb87e90d2a003c006800b0152297c52b801f0d821aec0478a81103217842ef89e50202435c9ae53d5919e47f6007800d0016118c00e81dd144e297c00f8a3b27aa22044d4832b066227bc5388399106a28bc5168a371b0a347c4fc93dd151247f4449887d10fe100c2008aa1134e110c9ef88c70d2a1b145408f2122c617829efc00b001a)) (q (ReplayFast.packedGroup 6 0xbf43d5523d9a0609428fbc2bd0f6147d615e845507ed3eae108923c8d5f1abc26f85de9eff35147474ee98d2a22f273ec78110f1325e15e83f694e31a5c79049d5819a275474946f1801e003400586f115423dfc64b8a9927a228ec20788e114e23ba49dd4a719efe002c006800f27a228ec2078c971532238445086451cf600b473b89ef0de22a84538802f00562a247d5936913ce39f42ea85a127622a0273ec397151219143d980a900c6003c0068067001629f434580cd27e229342d4887710e621741e5873713922a3410a8e7d068d3eae544840f11c222843228e7b001a002c007802d1cee27bc054806300ce4dcc52691f70c0a0e5c53e868b14f203342d4885d1f5621d41e589c923ea1b9606686e49f571ecc39b8a8d097a3eac2df5373881e23844508645001a002c007802d1cee27bc9d88a65079a184c53e937314f14ec6007800d00164fc49d853f780c600bc01580670baa4c442d1868ea7eb04c475cceb906e94fce12384e322254fc63508c7ea7df2a24989c61526254fb63c493ac992f3dfc054802b005a325c536840906cd4fae134876ea7d309a43ba4c9794e21bc45508f7f001e00340058c9727a6003c006800b13924fa454691f5005e00b48fd53e987a6003c006800b10fa28ec20782150732218c5178dd9279e0d1c1a18189001600340078a3b14be007c3d982cf080e268449087b7152a4f9e472889ea7cb10dc07c8372a7c312ec29b8508a7bf0f2480453dd90ca4f666a285e29e77003c006800b15123cec8384c97992e4f463789398a7671c643a54e178f8e00bc01687850e9d325e5388f7f0de22a84007800d001628ec70b8c9713cd3cfe4728f3e992f002c006800f14760f4c64b93b194864eec9d7c02f00564e6e33993958b46175a64bc39910c628bc6ec8d27019a325c1a382cb27114e4637781350b16012a9c4c0cd14be007c74585bd031a14ec9c2c407239b240c4cf4e1794e20e64431800f001a002c1e49391003a4e145448f7f081e29c41cc885f0152018c0158029005a28d45168a37201a30fc4fc9389029a072c0ed8e17061611b418c848507e2023c67681790a564e54151878b0e3e203c53c91cd0f514e56185800f001a002c136871f101e1ea43d993d91059385e007800d00164e4400e8a891efe103c53880a900c600a4033802d053a0a9c11d837108560fc41f7817905fa023c136852b101e1d9c53c859f1c2e15e29c8cf7f081e00a4006802d064a4eb4721829d0efe10fc1364e4391ca390a9c4ca2d187e0f247bf840f14e20e6442f80a90052002c01680f306e60dd4215823b07e20a8c14e81bd064a04840058063081e02a41f881bd02f216a4497885d0e3e1e2a9c2cf7f081e00ac014800b11ce079c804848b029a182c2208120a7031dec72f53778c0a418e2d09062a6e7228444f864510ea1a849d991f4a6d300ac014800b079a375c0ab932782a6076c0905313879a402285cc00f001a002c30a93af13cd4026015802926253dfe3788c1a9e77003c006800b0cae3dfc2d18a428de3003c006800b26d228ec804800b001a003c9b48a3b264e42e4005800d001e4da451d8a711e764db451386f126e6236c54488d9003a218c44089a926ee28b468f8695015200ac01486c50c6a2a0486083f11e4211f423b93e0a6ef218c5178d850152003c006800b1efe24bc54687b510fe224c4d383f90d961b241f79375857a023a9b9cf3b117d4dbe4cc8374a6db235445f5369a1723cec006800b001e233c45f84430896113453a808f0d92057a85ccf3b217111a6234870e99830f3466050b9917a42e446351fd8202178285cc00f001a002c4678a3b2013110c9c64f3b94e2402479d8a6d001e003400590b9144e11349b48a8123fa230434a80a90056003c006800b005a1bc41b283bf13ce4dae4328d451e4147f68fe8a6ca6d329b422686cf23fa2302202c903133e10128fec0a9005600b41b2847706cd3cee007800d0016402422691fd149a1b3c46088cf14763cec993c87f134d3cee054800f001a002c2d48881135205cc79d523589f218028feca7123fa4022917c6cb11814836365863aa3fb42e43f49369001e00340058a270732219c51a8c8b23f946f622688db22ff1b0446050b9889a003c006800b11aa230434a86cf038a06ec540917f13ce3c844ef89e31916266407e88d50fd2003c006800b217227bc1cb8375237a29a46c789e523fb1d548ecc4e314f146f61239368a2ff00ac01483cd0299439e0669326a17302a4015802d03b9402640a93b09e97091c1ce8da19b42218a779c44315c7103c1f74945815200ac01690088de302a41c9839908c743d453641dd87820d920c0c40907dd02a6378864503022a249e88a3713f2003c006800b03ba289c0548a3d065227bc8fe846310b20194017802d128a233c7e690b91de61a5437581cb15c62724791848d07f2226c8ec93949e470bec1934ae383022a249e88a3713f21bc4322800b001e00340548a3d23fa25147e686950dd6072c9ee83292172233c198885900ca0ec4245848f11360c647914945928a2a82378c6f114ca4f445168d1f0016003c00680a9147a0ca48fe894515422b8c7348f4b07663f3485c857726ed3d2e005800f001a02a451e83291de747f446790b9117d39a607981131e952b8e4a28aa1001a002c00780a9147a) (q (ReplayFast.packedGroup 6 0x1bc4007800d001643d44f7924313ce0e84534937527da279400e937f261a3cee9bf93771502490c006800b001e1bc40548a8914f2138c79d8a3b275e269c34b8fe70bbe1fac4ef8aa119164cc279dc4e315121bc443e8f3b15424e9479a537f801e003400588e111aa4e6451d494b8de2252c67752438de200ac01491890c26055c9888707129723849fb433f867e29144ee8dc710c22a644a594070726003c006800b27fa29a49ba89e5280229e252cd40f0de1252e006800b001e0e4c19f8a451b8e218454c90f513de1bc47a680a913ce0e84534937527da29644f2801d28222a8219fc3930de202a4007800d0016490c54c90f513de0cfc505894b15424dfc4f383a114d24dd49f689e5003a50466fb823b07124fbe442843d13514dfe4a58aa1067e276c9218a990de24dfc9f7540f8c1a387a9bfc43d26fd4fbe1c986f101520e2c07981131502489c9f754018de202a41c5838901e6044c11d8a8109c64d7a4a5c33f13b60e4c9218a990de202a422488d5071603cc52c811312962a0252cc6f1072602a4224838907162354006800b001e43d44f7806313ce0e845349401051a123c0db811d14b207a2a06c4bd2817195c2dc540991c221d2a00c3931ad14ff61c980a90de20e2c079800d0016003c87a89ef07422994989811315122a049138aa111aa252e4a585e0a1eb02a487a53c1805200b4151823b0de2003c006800b003a37dca00433f805e2a34007800b001a349c6e98393015229e425e8cc521ea27bc19f85bca6eb1bc4014802d26331e0498c524390c24f0454493fd14ca28b468f83930de2502460d86f126f202a4007800d0016490c51d887f110221f44d389a915420fbc9b49374a4871bc4a0581131cd22a0434a86a12485502e37880a9071550269fe8a650726003c006800b25b228eca01c40f14ea1bc4054888515423f34224838b0d2a39a296cd2d907f200bc54686f100ca018c44486570852224c21e887d0f6a2a846d6ca9511b236b296cc00f001a002c4a292d8a7fb0e4c054802b001e0034005802d27f94f065168d1f07261bc4054802b001e0034005802d28062a44a03909113920e8c9e054078de2306e224843d183529b61b28a6ca807217c2da8393015200ac007800d001600b479289e727fb0e949e0ca6d128a0d7c96cca3b08124e32792c6f100524b647929008a76718ec9c5c5770f514da640986c9118d47ee4068774a3b309ac1829368a283231c41b88c09f1b0ecc2fac1131b4d118e181826a805f4ff42fa8463153200bc01691fb27661de47c686f10152002c39b885d22820e241c883bb10da23042f990d0a283003c006806704d6023418282fd118e24ac3d84f8d8de20ee4751c8d5215917d622486f088c71bc42318ea32801118e2fa91d91522118c751880d154117d68ec8a910e2e02a442e4463a3b22a4438b8065001e003403384630bea0b0475187b11542231c895892b8c6614ba2fac6f10152003c04682670eea0e442fa84f688c7450405483f708c600bc01691d915221c5c3a687b31cbe29e4007800d00161ddc00e892b057a28ec7518aa1118e1a549e08a891e763e347aa5141a3b22a4438b80a910ba450446393fc9c2f0b043d84463a3b22a44016802f1cbe29e4007800d00161ddc38b874d0de2385c4e4846310be02a4032802b07f20d9c4f7892b14760ffc4d4843d125e0fbc1f882bd0f320c9c9c59141118e500c478514180c6002c31a9140a807003c006800b1c2e272423186f123b22a44016802f1cbe1ddc53c80a900560fe41b389ef125628ec1ff89a9087a0fc41f78065057a0c9c9c588db27fb3a8c550538b87f21bc4031848d091206d41d981e910c628d451b89731b960fe437880a9001e003400592db091a279c0e58045026a04cc1a080f304fa08ec1c851d9a3b22a5438c938aa7032364a0251d98e32385c40e875110be00bc01687910e9543c646790f088c702a41c983a308c53a8e007800d001621f49fe4e17805e003c006800b005a4e044f28e17003a218451a900d19164ecc53c8ea323b22a0427187190e9a1ecc37883b1005200b4a0193ff93fe0a728ecc0a90b4224ba751c6f1001a003c00583b1270227944308a2d1a3e217c0548a7d23b23c947518113272f0e2c6d3844918353a8e42f800f001600349c089e527fe27bc70b801d10c228d480693b314fa47646458a2f1a4e279c30f80cd1d453c9653c802b00522a0430d861709c6079c79285e2a3b30034005800f270227944308a2d1a3e1bc41d8802b00524e5c5328e1f02a62a0407991d90bc54e5e007800d0016385c00e93ff13de3a645178d271d2624ac51d8f3b001a003c00593ff13de4e044f28e99146a322c8068a2f1a4e03349d98ea3a80e3a8c3d993971476239c703889c9d471bc41d88029005a500c751829ca80f1bc43f487eb1542236ca02c449117d500e37880a906160a344138e6f0fd650062248aa0a76700bc01693b2a7ff1bc4054802b005a0eac1b253fd925628ea9c0c02f005a4e028ebc71923ad4fee3bb8e5ea71700bc016938a9d3f01144c88995132e349c7198dcb126a16e48f281330bc219142bd81cb1d3d4fe620a8366a72f1ed49cb871915194f0635f93c0a7e323a46f253d18e3e1dc29ddc58b10554ec6063892ca183048486081c311814976303925ca6e724744b1821aa6d3) (ReplayFast.packedGroup 6 0x1c7c408921a8153232c45f408f8802354a033c1bd023901964198710805f085469e402b897a34cc81f402989c6007e34b85de801f1b1c2fd400d89c612f4944400b805e2a3400f833f0de2003c006800b076a0ea41d983b1144e27bc4f389c910c208549e78a2f1ba6349c6ec802b00522a82031c119072100ae3788449005e2a34007800d001600ac51d87b51b5900ae467802a80530cfc007800d001621f444288831aa628ec4d382cf271200a2016c40301920d2a015c02f151a08541c087b325da227a014d3af1485007e19f802f151a1bc40158029001e00340058a7900ce289c4348a2f145a349c68f808f14fa12f44a58a810b72007c544861706be195c5328a3b02a603cc734922726a5007e0478a7d001e00340058067144e0cfc00f886912962a045168d1f0de200ac014802d1e4a079c548814d01e639a434a806314763f3455093fd134e500c7504063801a002c0078a79144e43d4031938d005e1bc421e8c2525b623bc3c94063911200bc546833f10d228bc25e800d0016003c4f78dd30de201940318429087a309488e402d811e29f40178a8d14f212f4007800d0016019c513833f10d228bc69385bd015200ac01689e7019a29b21afc02f151a12f419f8869145e349c007800d00160d7c51d89451d4a27ba1afcd851a4e00bc54680a90056003c006800b005a195c96c8feb06be03344f74a5988924c824a5ca79011e29f4007800d0016019c51386f10152501c1c5811313ce02a4015802d14da00bc54684bd067e21a49ab8a2e8a071944801408f867e007c007800d0016019c5138869146e27e4378808f1836418c3018a89001e002c00685030b4243d453c86f10152018c1c58389023217b40f4894b15424e6451d93af202e269c0bc86450d3629547aa8a75152a486447290b0908f122c243884711e1252e37880a9071200bc52c45039c3e1bc2047c6f10152023c0799396811f140c5348a890de24de4007800d0016019c5138a81067e007c4348a2d1a3e02a44a58aa108920e244ff808f134d29a63089008811f1bc4224800f001a002c5138a79005e296437886950d92422404782671521252e007800d00164ff44d393af27a5140e007800d0016019c513833f003e21a45178dd9005e1bc454c8503023a43441c381bd036e252c52a8a3b2732296646088c711b21d943c5494b801a002c00790f513de0cfc0178a8d0de201940318a75110a2a847e68a3b08522b4c243828d14d1140e37880a9272d019e00f8a79067e1bc4054800f001a002c87a89ef0a06019c52193772486252c4358a5915323cec6d3838b14ea11241ea4f3b8de20194006800b023a0e1c04481b704d6123c3be832695331bc4054800b14c30e241c68a5f888e047252cc00f001a002c9ba93ed13ca3cec00e4067951200bc546800d0016003c87a89ef097a019c4e4821514b228145038d39131a16e432286571476238497688a094b300bc81f8a8c80cf00bc54684bd0b6a2a24006800b001e43d44f786f106d62984031806726ea4fb44f2801d26fe162c52c8a3f0e5a28ec3d9889d0c8a1a2c8fc84e31ed529660178a8d097a0034005800f21ea27bc5028d39138214242718a4d14b23a944f34503805e2a34006800b001e43d44f78a790de24c4c47689e7261a29f425e80cd1a66003c005800d21ea27bc37888ed261a29f40178a8d097a474c00e8a3f0e5a28ec3d98877113e0fe485c401f803e2a649bf8874803f29e419f86f1015200a4007800d001600b44348a351916007c53482a304b6097c9d6823b13ca00746fb907b27822a842718757071629343f48119011e1b34463401f815200ac0168a6d003e0cfc0178a8d10d228d44b98a2f1ba6085452f872f005e2a3410a833d0f66002c007800d005e2a3453c84bd148609bc37880a91ee627947fe8389047641ec281827c9ffb1bc421e8445088e112453a808f24321ffc47793f69ee729e4378800f0ff61c7c723876f047609e413e830b008a3ff45328e1f8c0e387a52fc02f1ee62a3200fc33f005e2a344348a2f1bb2003c006800b003a43d44f7821527fe1ecc3db87b50f72007a1bdc4b10e61007e005800f001a27bc00f834703120d0a00fc00b001a003c4f78a5f003e240c4cf8343001600340078a3b07f2101c1bd889ea7ff003c006800b005e2a3419f8869145e374c87a838113dd4ff635585e0a7ef164c42553df9116400a9d2c60f11a621da998c8cb11814c463628e7893ff1a5c2f0433f801e0034005833f14864cc4513839321ea27bc1d28a65074629a4014802d274a27944309311146a322c4ff829d04761d649ef860714f2138c54053df801e0034005833f14864cc451393a513ca218451a8c8b072643d44f783a314d200a401683a514ca4c444ff829d04761d643788e1f1502138c4fd49ff805600a4192848513fe055a9d2c393001e0034005833f14864cc451390f513de0e8c53486f10152306c8485311801e0034005833f14864cc4513839321ea27bc1d28a65074629a4014802d10c228d451b8c8b13f24c4430389ff14f22a0419284e327fd4c46005800f001a0cfc5219331144e0e4c87a89ef074629a41d28a65274a2a24378802b0052055c70f931103962a0432286eb0d2a1a847268aa093ff00bc3a88029005a181c53c878b1502138c4ff82a2a74b18449ef53318726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f0630285d0a77b16c42d78a3ca75f15540d0806ea75b0cac9b053a3831e05e29ccd38d0d06420c7009397882e227a9c6c8a1113a106470053899876109c450537f8efe4dee12e876e9d971efc76553798d9e4dde22688c0a6eb233c9b1c81927514d6e57b80130022005451e5359838a046a9a9c32f0e3e0cb456f8329065644a42a4849b09421db43ba82691a564d2e3bf87e69c570dc43f48e2aa67303840748178a65b168c9bd8e78a62b02dc868531395d6004c00a801113cd4c362c486551531298642d8a60a5eb06740754edf99022f5a495c23b0f0e2c4c3c08b1715fe1e2458d88711dbe21ac3c4805f00c21e1c3f3878100fe020473088bf089209b400d81fb0e4e07e43d8892b10b93b7e3d987e90eae282c7a68dd314461cb425e8b03274a3b7a976c09f01360a84438829ca5cb0fe4215809f0136117c2248af706860dc4102821504760a74577408f842e023a96dc4950bbd4b6603f807d0102168c2ef869722e5331e406876c8017002c66352d580164d62945c00b26b5490e00592e4a463002c98a4d938016364a90bc00b26c525960058964a2f3002c8bc521580164ce2711c00b1c45367e0058d9ea41f002c97a508b8016422a8fcc00b246100860058020a11b002c8464e578016395a8f4c00b2429472e00591e8a2eb002c90b516f80164a2a89bc00b226d452e005916e9cd7002c735512f801644ba896c00b229502160058084a1df002c8775125801644b2567c00b159d020e0058082807b002c01e4daf801636ba043c00b010d00fe005803ea23b002c89240418016010256fc00b15bd163e005858e9463002c518508580164212707c00b1c1d420e0059082a157002c85545058016141283bc00b20ed38060058e009b13002c6c44e5b8016396a6a0c00b1a8139760058e5c98bb002c62e4cb9801632e2630c00b18c101be005806e98ab002c62a4c3b801630ea62dc00b18b53c16050809d1e0942e642d864106fe190a0a4c4a10932136436e801906fe01f4040869510b621642798aff0da62c1c320902f07c60fb41f481491646228445a87b082930cac04f809d00ba216c2768b1b1e6a195c58185d70ba203ac0a48486a16306840ca83f2a013216c2eb918101d53ff61ca934a993b21648fd46f7873203f44df8f2106e64c6c9ee8375265a1d4c9644481a012327445091750016402464e88a110b63ff488e91d30bae00fc37b89e10f6600ec4308a2f1ba61cbc10290b101d227bc1c089c90542120415150b180163ff44d28c3a993b002c42d90091ffa44748e985d7134a327237bd1cb223a40247fe885b0dee184c43591d32162228264ec19d18751bde80486f71142472c88e8ffd0f66216c4d290b9193a28ac30891d32163175c0ce90b0a3a7154c26850b990b61f7c82790f4993b002c4fd8a2710b200fc020801d0f16162c3ba88610fd24b8c51a46f78016289c8e5911d13c23ff43d98859007e01044208861003a28d485c900d0dee28ac4fd878b0b1632743ba51cb9ffa216c80485d10aa64474268517591c2289a88ec7cf1ff943d626885d6a173002c394885b20123ff44d28c3b0faa13442eb85d1001600f442d80410c02217c804819d01ca0644450861d0c7a23344d38883143142c61aa80eaa013002c7fe89a523953ff6005885b007a01047fe801d2012191433e8a2b2162289c4308a3713f242e452686010d2a4f1285cd0b1144e3ff400e90090cfa28ac4308a3713f219cc4d386450d2e4f1280bc00b10b6405a858d009134a1a1400588e122e9402644e90091149418e2a2852ea0730b549f150178c0a4492804c00b083e119423b840f1b5d3ff600589a51b113dce0c981769e770b543d74e1f8fd21dd26d4c00b007e00f46d48e1f06520e32792c2d3058131160058c449c3f387c4678a3d1432306c6d48e1f119e28644708a27083e0cac6708363017e057c452800b0c8a269444189a718ba19cc1148a4313920e7473f4da99c3e233c50c841f077e11ac44289a91b52057c4524da980160cac6d48083134a3c940ca817907de317416983669e4b067c9de80ec9d43107c0cd88a09cd3065c2464e1f883e057c44f4dad833607a2699c19502f130961cc8d5295430ef481c415f80161f3c4d28c3b084e1f5c3d98aa10016057c6128a27134a30ec213819f06c60e4c434800b0f9e27844d28c3b145e349c69986450d0e290c9d185b89a67002c4d28c3b084e1ecc3e787d71541057e00589a51876109c3e787d70f660cac0af8aa19142233c5504c458fd21fac56f89e482bf002c4d489a50fae31740af4c258016269461d84270f9e1f5c61288c9114231740cf89a718860cac44389a898870d8c1b383c50465309600589a518761f5c3e787b31543002c2138a19010600fc01e80851542289c66a83c111c222840cd819f09160d8c195845c954321845178dd31542306e44289a89543109c1958aa1077a08cc1b3819f032222842358da895430cac4f08ce1228e081452193a30e6929e60058a7895331a843734a95919a2272548c4bf096e310a546c6730b46229487c85d68ee31c7c3fd87709513178c2af85e095030914907875694fb03ec2f081ab025d29e647392d494eb084c1048c4494db0ec421e8c2494d3083c1a34a658892252e1d8838e928b03f4097402b819a00aa378c78910f50d7e476930c867f) (ReplayFast.packedGroup 6 0x1c9c02f833d0e5208dc3ae891110ae01fc03e80810f661e6c3968381097a2bbc58192ed0c26175c136927f1db219044958fd922e5515644e8b22a8a32bfc03089110eba1ca4a289453160628144e084bd28aa2bac3068615160e2c3c2c5850909c63da2a2ac06112221ca4a289453160612f45028d391d49514e42b94350bad514650289c11a7227f4664833d0e521d7402f871f0e4e2c5c11b8aff28a21814309860f160e2bac58784e30b161d64288823b008a4bb4577545195fe02fc9098b028ebb1d7446a8b27289b21f4a26544fa89e2c3c46f88d31f45513ea1b934116461fac4648b26a897127c26a503ba0762214a258afaa89b2384591544b8e4e1c944d2885910ae01fc03e80811166220c215917302ea40f4320544982ea19023aec7191222215c03087250eba2afc581475d9626512458d891128962c8c44e87b30eba2c9c81d92d3161e2bfc9a0c58b097a20949a0872ca8971d747d054498eba2c9c7cb891114fd1d769698b0f10e6244442b80610eba2c6c6f28783162e2c4c57f94350ba22c0c25e94491646227478487b3105e2c1c39688bd13fa1a54a1954499f6650de32b8e829f67028404f8fb2a84b02fc09a475d8eba50947858b22a86b127c2684f0b91022bec74bc09f013a3a5a3aed425164621dc4398aa3012201fc03e805f00ba020478588bf0eba1c6458b8b130f6a0f0493084291f820f2c1e98af71ffa2bbaa18c7191625509648888a110ee22743ca845f117d4b7e5818aff09c612f42ef872d24d7374c4ed5049893e474a7a2cb070d764b7a77bc48f088610a263bc09f013608ec1238aef07961e2415244dba1d209a2129c5db06d60f2404e809b00fa510211ec09f0136097c1db82a4824f509458b8aff209203cc09384db0ef62bbc63b8869146e24d411e9431258508f6093904901e6509458b84db0ef62bbc63b8869145a28d471989731dee1ddc58d8aff1546027404d809100fe01f452e808124d602fc052814f15d603ec02286af1e8a340ca1b88fb24c208f406480cd124a094c581830f2876176448c84ad0b0e47927a2d425162e049c26d904901e61dec5778c7710d228b4a188f44a4d7049c82480f3284a2c5c26d877b15de31dc4348a2d145e349c3bb8b1b15fe50d4093904901e6509458b84db0ef62bbc63b8869145e376477b8aa3013a026c03f807d00ba29740408f45286e498493588fb014603dc1a28aeb110621f41fc814f22e62c8c95f80f0a86f2bdc0798d63087a3cb211ec30d047a09fa7a2d04901e6509458b812709b61dec5778f4518ef027404d8c769e8b2bfca128b17024e136c3bb8b1b0d5e346c77b877b15de4124551809110d228d44b98f4501f601147fa87f3061a22cc177827e9e8b2bdc079809d01363d145754ef7a84a2c5c09384db0eee2c6c3bd8aef209203cc57f8aa3013a026c0488a5d01fa040407f839d15d621a40aa814f145e28b405f8dd91a36347c77b943725861abc80e8c2aa86f049ca128b1709b61dec577839d10d228bc693904901e6026c04e80fd15d6053c05f877716362bfca1ad4370c8a50ec2dd8b029def0e7477b501d886a1fcc4594ef780fe01f404083bf24d64982357cd1f0d5d136e77b904915fe50945898de310c228bc6e98d2709b603cc04e809b097a16f480e80bf15e6053c57580fd15ee0ca443e8885198a2c8c57d820527f13bdea128f68824f509458b871f15fe509458b904901e650d44328a2d1a3e28d47198973145e349c6e98ef71626378ca1b812709b72c0c589807f00fa0204030888310fa22148b98b2315f6168c2e884ad09a21cb424d87b30c821ebc1f288a4824f03cc551809d0136024452e84bd0bbe16e42de84d909b602fc0c5924f029e2bac07e812715ee144c29b87730476097c5778a7504f93bde77b8f96a88f169491d544589ee1db2a21c4ad0e8d3bde3e79425162e4124079943510ca28d44b98a2f1bb2349c03f807d01021d1c3a484ad040a510c930901d1606511405f85cf1dee0d2aa22c07f00fa020495e942aa03b027404d85bd017e033480e54438e9208143a384ad01e650d457f809d013601849a1822715de510c58184cf0b7a126405f814f15d6011413e823b0ee5510e26589a50b4e03842e992bd06dd50d604e809b286951060ab815501560482a1fce0b163550f63e78b22a09301fc03e808110c228b468f85e127fa489ca1b917320922c3aa1dc64506de19a458794398d423d7263bc393074e31daa1bc0a1013a1a54350870d161d50d61c981551d2a2baaa19cd1f1d1d50c63508b0f00fa01fc04086ab22e6027434a80a120921c32a12d425161e1a84a185425a84a4b4aa18c861145a347c78d85dea85f18ec8b9542d80fe01f404085a32857220c8b9542981ce174aa13c259054150964738f96a8473c6c83d50a5813e027485254218fa213243d485750955507e21e941f032230daa0fc3a906c55076192884ca6971dec9a5541b884630eaa0cc789077221d2863c415218d48e66139238a82f0e34231838aa82b067c6e89413803203b2a08c2bf0f5d50061b28361033a5002a07c32b06c2501e208841300dd500e196871d06ca0d843a4874b033a154ca00c2e300dd28764828a1ca7ff0cdc19c8a3ca7db115440a88c6a7c70af41f783070f554f76206816d03454f062d093c0a78b16c436381710c79)) (q (ReplayFast.packedGroup 6 0x21f48074ffb8a322c8c7a28fa09ed3081413e4d39801a18ec2968fd099f316a431e863b0a5a217405c902f066e269266ec0ed06cd15762ae856310491466473851893d314b431d4519a5a6518c69c8b1f0a323374575861115fe2c0c43087b3145e374c74891da8a3334e458f94630f664b4ca338b130a322c1c3018b0315fe27164338a2f0ccb374c74845419c1a2bca28ccf6911423fec69c8b1f1626028404e8f690e224b7c040807d0bb61b6c45083f90c422c9ca3187b30d2a4b4c36e8cf928de2c0c30885a315d62bfc4338a2f146a374c6ec872f262e347c96187b311122a8c52e820f042e1f2447d8b1b138a1abc28c834513d22c0c0488a5d017e03242eb891d0cca12b42a0546f9a722c7c43294630f6651b65178dd31d222bfaa35c04b02694b7e7a28f69014202743888d39163e4b7c7f6869510ce28b461f8d1f0bbe1364788880d18d608eca34c44908560dc457b54678f9e518a60fc77b183d4b7ea3191db1a722c7c58b8f451ed2028404e87110d2a4b4c96f861115d62bfc66e94659bba3a3a96fcb171e8a3da4a3187b301420274388869525bd514624e885c9a734b4c3078b030c2a2bac57f94630f661f3c58984bd0e5a281469c85bd019a5142a31cf69113951863ba876d051e1e4a81dc4a70a5e16c44d24f698cda0dba483cc3f190900360068f688f3712f4546400d8f362c9c38c8b13001a2c7c4308a2d187e28bc6ec890716463f0c03f807d01023fb4467889d114238343ca945d24c11e6e38c800d163e21845168d1b0f36241c5918fc320762c6c4728a7ea8b30d940559076a89f03e40e78132a7af073c375513b8c8e45ca3cdc69522761c64589800d163e1d443cd8b03120e2c8c7e18857010221845178dd315fe3a443d9889d27c217e447393d6a7c3129427c53d7a2761d443cd800d0102187c393872528b2269267bcfc319ed44ee38c8b13001a2c7c3cd8b031546024452e8b0710c228bc51a8a2d1ba6349c7198c8b1a3e33a457f8cc51d2212f42718e8f059a16e42de87550eb2178c9f0818b05e24f5a3cdc71900c250d43cd4a8d90c23264398479b951a1e6c4838b230e323f0c42b85d7162617443938725134a036c575800d163e020403f807d01c249841d28861145a30fc5178dd901561874a27913b119e2274450879528bb4b9445f4a8d80fa01fc040879b22e61c640068b1f10ae241c5918fc30ba2175c38f8b1710c228b468f8a3519161c9c39289a501b62bac05588590c062bfc58384e30eb2177c759823b0d562bdc1c88449164d1e6e4838b230e323f0c42b85d70e4e1c944d280db15d6003458f808100fe01f40709261074a21845178dd9015a19043cd8a8ca86319cc1b74907a862003458f890706de0dfc322885910fa21845938a2f1b0a1c9ca2e889311020fe457d8f770e4a22f44d287a328bf05d41fa545d8f6a2c6c46c8fb2a8b7027c04e809b00fe0e4c0a6810b15ee09b41ce839915de2a84579545990ae043491a545790fe45caa27c7250e3e215c91a49078e4a1c9c4d2890700fe01f4040887f22e6513c7da54538f6a2c6aa27c85718b1241e4838fa09d7b21641d8838a9b93218458f49079112241c38f8b171d7a372457f4ebd80be018438c87e69b933af434a800d163e1c646e48f451eff3dfc4304ebd91ae1c646e4c00d163e2c3c4308a2f1b0a241c3d9885700c22c4ca1a94370e4e1c946e48b03134a3af42e885d701b61872483c907163650be050809f1f5b1ff477cc8d910a13b6603f807d0102195c3288b0f0d6a45ca483c695001a2c7c57f89071d7a2c1c4308a2d1a3e3a3c7b44ebd80fe01f404086c50d7645cc3258b0e920f003458f901f0e32241c6e4c7250e4e269442c885700fe01f4040889310fe22041fc917315f605d477c864099973904396400d801a50c23aec6950d2e50ba006c75d1222216403f807d010201843948dc916361c7c58b800d0c0a514c5838aff017e138c3938725134a038405592611db23af4438878915de505c10a8ccb15ed3b66040807f00fa003403089110eba1ca4a2987270e4a26940709261015a1c7c58b8aff0c0a2c1c271860f161e50d442b879b1db219044fe91731a3e007a75ec0a1013e213c42a87fd11ba3e8a006cb0315fe372458d8ebd0f122bbc3ae886b097a1c7c58b80a1013e3eb442887b30f921cb45918a05286e270458786090c2a2c1c0068aea9f5b372458d8ebd0eba21ac48887fd105e2c9c44e8f969d7b1c7c58b8dc91636028404f8fad160e138c75e87e90ffa1e547f38b2710aa1a844748b0e9d7b028404f884f10a61ecc3e488e91d063af45914fad9b922c6c3ae80a1013e18245878fad109e1ecc3e4943716453eb66e48b1b0142027c3ca8c6e9b931ca4488885700c23eb45799435289e2c0c2eb80e11b91513e38f945716461ed458b887d164e2bfc488807f00fa0204a2794371d062c3c3288f0522e5515e7d6945199ae2bca7d6c7290eba244404f809b00be0cf4a28871f0e4e3eb411b86051d6a2bfc581872d0e6228fc3d9821516462bbc44e886f10d60a9a7d6cb07162e514419e87290eba2a8c048805f14ba01843938725046e26940518aff286a138c76c945716461ed47658a3f1b721cb41c08b03042e083c2588aef0c1e23ec9768b0f123a08ec32e84030eb23eb4449545792223f66470889c9db3) (ReplayFast.packedGroup 6 0x4984551805f14ba081411b8343068e07ac0c488fe9ebf241c58f809f01363b5c14e8b170476508a7a3c023255a28b461f8a2f1bb2020403f807d1d8249844838b1f013e027404d8939040a0854577829d04760dc41ba842b01e6121c0a683f923b524e604f809d013630941a383f9017e121c7af814c804714645878f190c0e2c1c3508907163e4ab45168d1f15fe4b0c2da8123146e27e461f8a2f1bb2020403f807d1d824984551809114ba0f241d98aef15ee085461283470312493c0698939127623cc11f8371086a10dc0114f19a55a28b461f8a2f1bb2020403f807d1d8249844838b1f013a026c0938b070a0216847a38f1915ee3e7c1e4924b15dd3e7e04f809d013605540ab80f323b63e7c1b9544d895a1cb2760cec11f2d40be1d4902ea55b241c6e44f8f840a3bc2760cf8f1606107c3948fc31d82241c58f946d10c13e3e20f87291f8622a495684ad1f1e3aeca4452ad920e2c7c4308a2f1ba6107c63b872c9f1f027c04e807f00fa169486985d706520cac1a88f6788ba121a796cdd30e5931de3948fc31d81241e63b8b0312221ca402e8061120e2afc795944d29253cae2ec85d30b4a1342483cf2d18ee2c0c3028b070c262bac7958aff001a027c04e807f00fa02049308f6709b251346c78aef042a0e840228f8f15ee03f46b8823b0ee621c4247849108560fe44838983068535c66b883749ecf513463b8b030c0a2c1c28c8b0f0d42184c5758f2b15fe363c57780451ece2c6c7c7858b15ee144495691449ecf028404f877d1ecd3cae63b8b0312221ca40068061289a525479580190b4e13442eb942d815e2172795cf2d285a3caa796ccd71f2d3cae309949100fa047458b8b070a322c3c3508aff09c62bac040891100fe017c02e806124c203ac2eb84d1003608dc79583b51b4e3cb2795cb1700fe2bdc136911325da3caaa4ac72918ee2c0ca2694910a3222a4040807d0db2244403f805d00c22afca4a84d10b4a126c31d942aa92b1764a49d1811bb603aa55fc0190b4e2afaa48c91100ba018483086052782375c6ed84d1291f0064075516799de375c08d4ed59e9e22ca63bcf9718ee2c5c4708d8f15de020403f807d19ae498404f809d1daa523a783c3a124013b5628c8b0f07260f3457586e515fd31de63b8b1b0a322c3c43e8b2311c23c1c4888aff22ce4d0263bc87d1646238476a8f07013e027463b948f8922324e2078f2c98ef0e4c1da8af718ee324a783c519161e028404f87e90fd63c1c58d8b2311d621443d9948da86e2bfa967c613259d522e25f9002a913003403f807d0102220c42e94878b4645caa42c329265d520e28c8b0f00fe01f404085a90b4245cc581869b0c8e1baaa40c00d00fe01f4040888511062bec8b9947f8662409280dc7b516361df480d547d8f722462783c7eb16362374783547b8b6216bc4d25479813e026c15381f1054951de15382a503e208daa3ac07d00ba51d400b82bf02ed51d603f805f134a05d41605473894213e2969c5ad10b9499e136829c9e5f1a846428f2f228947ee3d98c50a06b00342e184cb2069476e05f834501ce2bca807c6ab1d1d1b6e04080610b46169c2d2852f1966269228cc5191646403c36d5021899640828b4c81b0f553b66006885c8db7476c28c8b230142027438886db0d6a3e8236dced916064b4c3018b070c1e2c7c57f861115d6028404e91db0e221a54551809100fe01f452e80810db645a458d8861146a28b44b98d1f1e42178474785df25862bdc07980fb01ee2c5c26f91fb0476097c57783a7008a09f413f830d1bfe30a4930820711ed47ee76c8b0325a6180c050809d23b61c44040807d0db62c1c34a860f163e21845168d1f0bbe136457f8e8f162e00348fd51699db22c0c9698603160e01f404080a1013a476c38886db0c1e2c7c57f861115d61a544308a2d1a3e45a28edced9160619a41b751699e423a3c57b8b170892362a817c43d21493b6628c8b231db23e8232fc65f097216e27fbc09d013601740ab8155015603c27a2c3bb10f13b6646d8ed89e0b0e2c8b4838e9db33c140918aa3013a026c0488a5d25a63d1430a8b1f15fe3b648178b1b2006218425684bd095e28bc51a8a2d1626349c8068e33191630fc68f85bb017e476c58b84e31d1e178c34a80f303620294726814d15ee3fdc3f4875b21ae091c61688f30b02244c9334ff787262c6c34a8e4d15ee2c5c0068aa301222974461842b28e21ecc2ae8ff6a8e31d1c3a682970f21476e28c8b2300fe01f4040880d117a1ad4a2b502f9db22bfc3fe902e9db3146459180a1013a191476c8710a05f027c05088510f663a0c7f2c7c716253f7e05f814c9ecf1fec4294f178142027c4018f669e0b40bc5938fdf15d63c5c7828fe5163d3c168178b271fbe1464591807f00fa02044888f0528ad3fee3bc88749e2f3f7c050809d1e2e1a548ed87109e2f28b468f8a2f1a4e40bc5938fdf1ff62bac050809d1e42178457b80f328e21c443228f16a8e3349c8178b2715d614645918ed91e2f3a4c78b546f8efa391a8edc5b51fbe4b4c7fd85db1222186a7c7c09f013a0ed44428f8f091d3f7e8ed8fdea8cf16bc42e51db90be3fec2ed85b511b6476c59354638762424291bc563246d31662d88c58a5bf089c1b351db8c36049a716c4ad1c5940be28c8f969ff714645918ffb201f))) (q (q (ReplayFast.packedGroup 6 0x2d42fb811c9213090c58d87b50a322c3c2c5823f0ea2008c593892310ca28d45168a371c6630fc6e589f9121228741ba49098a322c3c2888561289e3c62178c24316362c8c3da872900be01843f38519161e162c3a88de300462c9c00680811d2a21a451a900d1c6620943f4876d09b2142425e89091605090e0118b2711b2008c5938243163e200c00680a1013e01fc42988510efe1ecc57783a705e21dd46898c7704d207ec68e8e91160534760118b270a3201f40408c670b42168c36988bc98ef008c5938aa788923c42178c045074e08fc26c82f115ee347426c84bd1606219c51a8a2d12e6347c13e8969042a2bcc2c2c32918cd0bc626c8045074e1464587823f10ce28d45168a3712e638cc68f8dcb04fa144428782151da212f45798b07160616842798ebb18cd090e4688f16847f008c5938c7715ee248c28c8b0f15fe08ec00680a1013e3b043ba876f09b20bc43bf877d15de2c7c11f8243008a219c51a8a371c66372c288850f0afe16142588f0d02662a9c3d98ef89e1b2a8c0488a5d01f203d46154aa78a322c3c4338a2f1ba62a8c0488a5d039e07446148aa718953b4607e91450dc604ca4b4c519161e168496c8b0685e32bfc28c8b0f1636162c11d800d00462c9c760877509b231dc57b89231e1a2c7c4318a351c66142425e8b030e521d446f1808100c20bc43d989098f521eac25084f70a5e168436294750c790bc60118b2715fe14645878b1b0b1608ec0068ec10eea136463b8af712463c3458f8863146a38cc28484bd160612ec2588a2d1a3e28bc6ec8dd30e521dbc3c9826f1da2288c3a88aa3012229749a3882d05e224240e781d11e324d4458385a109e63d1c1288969189623dc16380a3262e26948798af29e8f07b43974f19954602443fc4909804614645878aff18ee2bdc58d858b1da227d47868b1f047600345938ec11246218c5178dd30e521dbc3c9809f01361bb434a88bd118e11ac484829c943b14645878aa3012203e409486ed0aba1fe650e87f89e1b2c6c7688a230a322c3c57f858b04760034760877509b21dbc3c08aef008a14444dd8dd31e32008c59387b320363c345914f1980462c9c11d800d0ede1e045778519161e2bfc2c587750e520204416827123fe23545819491117a13dc0a490d29da314645878aff0b1608ec0068023164e3b043ba84d90ede31dc57b89231e72371c2888863008a3d8458f4ec1804620345934c7798ee2c7c4e7c023139d31de57f823b0e521d446f18023164e048c28c8b0f001a01fc03e805d010231dc7608ed110b60ca4682833524c203ac3728b030bae203424c87749da3008c5938c771a863b04040807f00fa08ec0118b2708920e241d49261042a09bc63b885f0e521d446f181231ba637645698afb1da211dc2078d8b1646514c3974ed180462c9c22483910e521d446f1800d00fa017474b933d07e23d4446c8179023a1e4c36285a90c761e943b74ad3842a008c5938ad306862c8c1fc8c789d8308ec394809f0136017c5778ec106520ccc11b83b105393b06577823b00462c9c74dc4491cdd31de1c983a7074a2bbc579844906524242491c39b073e2bbc6c88b1e920f175c2ec85a10c39008e040807f00fa3b0493085191152008c1ea8afb15de4ab45178dd30e520e043d9887d16463f0c36dc40f1149008e4428afb1f2e09bc040807f00fa3b049308907163e008c57583a5255a28dc4fc8a2d187e28d48068a2f1bb214645878729013e02747e1840f014e2bdc9f289231d3612344728b1b1e8e02fc0668b0318ee3b4436d88271e323d7e10b82c706851b6e9568a2f1ba61fa436d944d0bad3d1e9568a2d187e020403f807d1d8249844838b1f00462bac1d293e50a322c3c51b89f91b9628d48068a2f1bb22a8c0488a5d068e0d1410b8c771da23c64413882d05e645247fa8185031a245c9c84f199546024487d90989da3160c3f893469d371ca47e1846b1141248e040807f00fa498420780a715ee3f0c04f809d0136017c0308487085632141b98371160e08ec14e8205046e0d1c7ac801b017e0494581948321e9029e04f809d076210f42434023813e027443e888516462bec207802315de0f240538e9a8047020403f807d1d8249844838b1f110a2bec43e8b23081e3a740118b03255a28bc6ec809114ba08549e78343068e2a3416780cf086314f49c240a7920e2c7c040807f00fa3b049308399255a28b461f8a2f1bb2027c04e809b1272081410a8aef053a08ec1b88375085603cc24390f90299008e9568a2d146a322c040807f00fa3b049308907163e14645878729013e026c02f8f190c0e2c1c57f86a100460e4c1cc83a315ee2bbc053843103d608dc76b829d162e08ec6fd40a79a3e017c92780a71d1e248c58b80f304be3b5c1c688ff83ea08da218c907163e020403f807d1d824984011839915ee0e8c1c98519161e3c643038b070d424ab45168d1f15fe4b0c45486d90246346c51a8e331546297447988f71226011c92b887d164610c444188b322e61fa4747916f162d10c6551809f013a024421584311da2121a011c519161e4ab45168f190c0e2c1c3508d1f15fe4b0c2da812300463d1c57b8519161e1a849568a2d1a3e28bc6ec808100fe01f4760926111521ca404f809d11fe3d7c57783d5042a2bec1a1843d1f3923fe040807f00fa) (ReplayFast.packedGroup 6 0x2bdc76b878a81a70e641ba8345014a034a67bcb2300962bac0118b27077e3ed422190a492bf02ec011895f164d31e605f8368938b0afc3d5495f91b22c6a05dcb1f00462c9c05d8b2312be2712569c5a91a192afe3f48756938b008c593808100fe01f49308d3f1646012c5758a1d07922bbc4e28d42943b027c04e805f00ba3bdc24849c59ba625f41c040bb81762bfa4b3cd270b71150612b8388847f008c59387291f8631da097c8611a8a27fa05dcb1f00462c9c3948fc3113a1ecc05d8aef18f2008c5938d3f279d02ee0118b270e523f0c58f80bb113a1ecc28c8b0f1636162c03f807d010204bc9308d3f10c628bc51a8a2d1bb2403461f88250fd22872097c12f16061ca47e1889d0f66012c575809d01360f0c07381570c0e3e3c762412f8e523f0c44e87b30a82008c5938d3f1389012e02583f9025e259c59180231e162c9a025c12f12ce2c8c4be804b190e291c0068893014e220457d885d065608fa4bec023164e1ed47d98b1a847f08fc0118b27025e3a5a11fc08100fe01f49308023164e08fc58b804b190e28d44b38b2310c22c7c0978aa3013e0274048805f00ba10a47e083d308862bdc24788bf0ffa0f2c58d8aef12d31ed47fe49678096321c51a8861163e008c593812f0e523f0c44e88a115a60fe43d9804b140e263403f807d0102107c930834320b2081457783cb1a2504be0258c87146a008c593886111aa2c7a053c519161e01fc03e80810cae192ca438b028097008c593804b1636029c46c8023164e3ecc39740a7825e2c8c0258b1b00462c9c551809100fe01f452e808111b23ecc053872d12ce498410a8217041e2bbc3c48b1f15fe21841d28ecb096228bc6ec89bf1102246457d88f31d2e0fe498b4967825e2c8c0118b2700962c6c46c895f9f6a102474b475d8ffa1bde46c86e1888622fa127c88115f6020403f807d24c202fc93f834507f23222097c04b163602ee0118f75164d029e0118fb1164d012e025896716461ed43968db900462c9c006807f00fa020446a8b1f10c228bc6c2812f112621fc44083f9059645cc57d84430176029c3628cf8814f027404f8023164e110c243823f162e2c7c4308a2d1a3e30fc51a900d145e376458380a715de08545798aff205e138c77e40a78a322c3c048807f00fa297404083bd014e498437b8af6825f012c0118b2711aa259c59187b50e5a12b428c8b0f024601fc03e80810c8a195c3258b0322e6168c2e885d70c3a003402e86c510ba34e405780ea8097259c59187b50e5a12b428c8b0f00462c9c03f807d010225a458f8861145e36140258e8d049e191432b864b160645cc2d185d7017e038409786c51a7104be28c8b0f10c228dc6e58a2d1a3e048c03e8b07023a37fc57b80fd025e1b84790424f8f6a008c1278b268097020403f807d24c2259c591823f162e21845178d851bb20e944df87b50702023c51a900d0e5a008c593897d009614ec127c88111262bec1fc8e968097259c591823f162e21845178dd9074a26fc0478a3519161ed4396809114ba016c4d8804b19ee1d5424a84c08097259c59187b5047e2c5c1c08519161e21845178dd9074a26fc52e8091011e312c48a804b00b626c448c895f1b72083c51b8dcb146a322c3968aa30fde1fb4492875d039e1304099849501f2093c3ac497d8f6a1464587809114ba3b2c2c58edb18964d1c4be87ef062125a611f8b1712ce2c8c3da872d095a36e410285190246003403f807d00ba02044888de324c20e045778abf0476347443b8eb515fe186458384e30eb2284449a896910ba175c05790089bc7259c5918db9040a39dc7da496780462c9c3948fc312ce2c7c464889d18ee1ecc0918023164e01fc03e808124c20e04397872d15de08146898abf1a3b0ee468e4abf8e52017403092ed15fe12f45818f2b157e03aa68ecaf7047e2c5c11d828f10e63ad458380fd1e364d7a689c09f013621d443b892b05392b4e03f807d01023f0420f8af7072e49824b3c023164e3fb40118b270e523f0c63b808100fe01f493089670fd221845168c3f145e376450ec023164e1ca47e188cf28ba22824b3ca1d0b6a1464587823f162e218451a8c8b201a1d5c3aa91dd15a60e04397872d104a209c10b84950b160ba426089b112ce0c4267bc23f162e14645878861146a322c3ab900d1d222094413858305d21d7250ec023164e1ca47e18a1d18f32bcc63bc41f18f12b4e0118b270e5233da50ecb0310c228bc69380cd24262bfa3aec519161e21845178dd9019a29a451b8dcb1a4e2a8c0488a5d07021cbc10b9223245624540e7946a89ff136428c8b0f00fe01f40408b0709fe177c25184a10eb908fe11f8afe848716b42d589a4847f090c58f823f00462c9c491c8d51e2108fe0118b2708862bec11f8f1c85e330fc1b8423f80462c9c1218b1f1f822bdc491823f0e521d446f1807f00fa020466b8d9124c22bbc02282151af22b4a121c519161e090c58d858b047e008c59382f11fda233c4348a2f146a28b46ec900d187e287441287e928d222fa50ec08100fe01f40118b270e521d446f188cf1c1a49847f687b3114e4b947884909a2762c0a178c72910be090c178879316362c8c3da8519161e162c0918023164e287457b892310ca28d48069347105a0bb44844a1d901a003403e825f089229943ba9463118e)) (q (ReplayFast.packedGroup 6 0x29c1e4802316260d4405382530442269411e80db28b60814040807f00fa371c930809d01360534085886515ee28bc5168dd9187e24e2129c08100fe01f46e3926106a208f458b8519161e029c0118b131546027c04d809104a602fc06d89a507920a9c14e87850476095c58d8aff15ee162c1cc934710ca28bc5168dd9187e0d141ba837107fe4d22129c0a7079208f458b8519161e029c0118b13013e027404d8157054e181c3c28b0715fe34fc4308b1b09c628bc51a858b1b0a38cc28482531d85372607383c306c9371e1a88d3f001a3f4255dc3f911250d4611e80a700462c4c006809f013601fc02e80190036132c2d28abb0bb614042e885d70c0e03ac116885d20320d449334d3d81ce187255dc023162608f403f807d010213f455d9456937b094c6e38a4484a7191443e888111262c9c57d83f91eee3a5a11ec0a700462c4c28c800d0ef63e8475589bd0032132c2d28d2b1b922c7c74a8b071a7a0dfc42e82530baa187411e833b101a3ddc45e425380462c4c3bd805d01d6172c11e825315ed34f628c8b1f010201fc03e8023162634ac930800d0ef61d2c10285d10bae187405f823d1a7a2bda74ac05d1f2217442eb860701d5372648893c11b9126f67d080a700462c4c3bd800d010226f427b8cc6937b029c7d08eab134a3a540118b130ef600342ed85011d6a2c7c4de8cc69d6b50b483049bd814e3e8475a84d90bb6140412f8af71d56269474a8aff0a322c3c7cd8865146a38cc4de8b1b0b16142425685d7015e319a75ac02316261dec00690ea9d57008c589877b013e026c11094269d2b008c589877b001a02042d385a1134a13dc6114dc79b8e3a62746c22d1d55382e1168de3877a0d8269ec3991a7937260118b13010224446e485d70996269427b8cb09b93008c589805d1b92184c2e68d2b01d537260118b130ef601746b98d25079e03aa6a2c613079e21e26a1c33910b902ee16582c704f1029e05d8b1f1a7e029c58b8aef1a3a2bdc1ce8863146a322c0118b13001a01fc03e808110fe220475f885d22e62bec26c8339066e2aec4d24d3f80fe01f404085a328ad029e0538d1d80462c4c03f807d010221fc440917315f6168c80840a781762c7c5778023162601fc03e808115ee0e744318a2f1b0a21f4593880d014e224c1fc887f110245cc57d85a3193a24ba053c0bb163e14645878af715de0e7443e8b27101a218c51a8e33201a008c589800d00fe01f404080a710ba344c3b787750eee1364440888f16362bfc57d858b1db614441958277184a4982689c1fb04d1327628c8b0f00fe110c19c833709b6231c4d28149193926f60118e0b162523fe0fd885c8177008c5898aef11fe26f458b8779001a02ec26c902881772bbc47f89bd162e008c589943f15de23fc4de8b1700462c4c3bc86050a322c3c57f80bb15d60114006807f0102162c2888f39144620943f491990ede13dc00d84cb0b4a09a480c91b6937b18145838519161e2bfc05d8aeb008a138c6898b1b0b1626f449f4d1380462c4c57f8605160e138c05d8aeb0142027c3c188eb249a21d44298af707261fa412380fd0eb633de9b78a1291ff008c5898aef11fe35cc58b8cf716361e0c475887a99ef14645878aff01762bac02289110b1624fc79c91e50a2212b478d93c1160d24fe28c8b0f0b1627d45118edb104a0c3418787e90a322c3c551809114ba1fac3f68b272542235477448ff95de02ec575802316262bfc28c8b0f1546024403f807d14ba02041c988ff0f061de44368b1b162e162c1e083b524c22bdc49589f514463b6c412830d061e1fa43f587ed25423ba4593492b848e1464587858b008a25c44c98f3904fe09f41ba91e50a220c34103849509c23c3247fcfa111aa21ca11fc8eb234102ee7d0804b91aa4602011c023164e02ec46a80bb00962bac8c0823f164602ec47f892b00962bac1e68ff691ff24fc05d804b15d61464587861311fd24ae11f8cf691ff5234581423f80462c9c7ba80bb11fe003442e804b15d608fc4959181016124ae05d804b15d60f344958023164e02ec39488ff001a21740258aeb013a026c03e887710ea053430680b70f1a2a9c090492b80462c9c05d8911113a23fc006885d00962bac04e809b00fa0f3c43b8875029a183449580b7024225f62248388927f02ec48887b3127e25f4a2a493f8176008c59388c911a2514c59148ff817624440118b2711fe24fc1aa8d130f66229459187b512fa234458d4d1391fe24fc05f804b15d602ec4c38b03270e2bfa67cc4a1225124fe0258aeb017623fc1e3832f127e027404d807d029a055c4afc60d024123fe49f8af700462c9c05d891100962bac394807f00fa017c040926112be232444e88a10f660fe48c083cd16062bfc25e89cf15de23fc68949cf872a41424afc0bb00462c9c46a80bb00962bac0118b27079a287249fc9cf0175034e0f982328177008c59380bb119e02ec0258aeb00462c9c394800d1546024403f807d01022c8c4af881d0f6a33dc93080d308d60f241d9847715de2bdc4408afb1ffa136c58b880d1cd9034e040807f00fa33dc930851912be207459187b5163e012c0118b270e522c3c04f809d0136024452e8f1f0886121c1fc8dc9145e28b46e98d851bb230fc449872f0cae196c32e8205042a085c4818aef127e0a9c14e823b01a6) (q (ReplayFast.packedGroup 6 0x1fc1898af30e9a089c13583d512562bdc123824301e6257e4338a2d187e0dd2121c02316260034127874d044e090c04e809b10ba0d5c1a7814c92570ca408983ad07190f560118b13001a093c3a682270486081458f8aeb008a35741238af7001a4062189c0b11636093c0118b130f0a0cf40118b13001a017c3a68f3104623b642d48f8884a7005c075424f80463f92058c5db0a02008c589807f00fa02041298b1f0f0e1de49e08aef016227d451183d524c20c4c4958b17048e0dac0118b13049e25263d980a72879093e040807f00fa498458180231626003402f8c610e9a005c102893f15d60f34127493f808a35e47ac492b95ee3f04a408b2687ab2c5c577892b0a322c3c2ed850127822c0c0118b130b160034551809114ba091c1ea8aeb0736011466b8b23014e1eec3de86570f663d54377874d035607441028c4b04fa25d44e0851109c230a43f7919092731fbc93843d599ae4c8c7d140b18bb614041298b1f2782008c5898779162e1e1c5778f4d01620f54495824707362bac9918df7164d24ae57b8cd71f823e8a1eac253163e008c58987870ef2176c28093c101623ce44c98971129214645878b03162e2bbc2c583d515ee480419483af1c3a01148f284b9095e24041028227050209f4a0b830f048203cc75b813092030ca483b9459002e505a1eac02316261de458b878715de003412383d515d6011413e820519ae1d3459187b3014d0f560118b130f0e2bbc3bc8b17048e027404d83c70c1a055407983748163264c4a48b03162e2bbc2ed809d013601fc03e805d0102498418983d5048e24ac1ba8aeb01e618340a780b101e217f400c84f887ab2bbc040807f00fa4984189851915ee48040668045026203cc7e083b51b4e0f5457d4313872a3c1a129ce3506261ecc1298b23103a008c589800d013e027403f805f0e9a21f459389010f5607cc1608443048624bc1f0832b090e0a5c5574901801a008c589874d040a217c04f809d00fe01f402f805d010220343c89471045a08849308a1d048622dc24383f9085230948028af684a7146440e85db0a02008c589807f010233d49398253083e103c40d8afb0ef6486232fc01902ed0c4e5118519161e162c2ed8501014e209459187e904a7008c589800d00fe017c3e787ab24e61d340f9840f058108f655787aa8293008c5898519001a1d1c3a682970c2e3fda053c0a716061464587865700fe01f40408149047a2c7c71a8a4510fe224c440917307f22bec7d0800d08860fbc15f947b10b908f611e80231626094c27f8b1a84a72bfc28c8b0f014e2c0c1898b070cae162c12989f514463d5454c88250d2a40dc59342538a322c3c2c5823d04a62bbc1898b070782029c58181490cae2a8c0488a5d13a227742dd865f017e0d8c1fc8893148e292480689f91db620947aa86ef061e0bb491b86a30306249a27fc78319cd0c4e0a4800d00fe01f4040887f204a45ca11ec23d0626020403f807d24c222247b18af7072a2bbc49c8fa08627020403f807d24c22c7c80f8519161e029c58186571102224c57d83f91d3908f611e8b1f11022bec189808100fe01f493080a7160622244eb898d10fa2c9c49c88d515de3a5c50e83f9079a3a145754313847a2c7c040807f00fa49840538b030a322c3c32b888910fa2c9c46a8a1d079a3a4c575423d9f6a14645878149014e2c0c32b8023162601fc03e808110fa21fc4328b2722e628bc6c2889307f2110c1f782bf28f624ba0a4c0a716061464587865700c201744448693001a01fc03e808110b608f458f831324c2220457d833706720cc44d28af7073221945178a2d1a4e347c43f887d22e62c9c2dc852d0c7612b425586c5029213fa11ec23d06723ed21c1c0cd072e0d1211ec23d06270cac7da423d847a2bbc28c8b0f014e2c0c32b80231626003403f807d01024984798838315d6033469f8dc70e9612b4696800d047a3cc40118b1315de0e0c57580a71606020403f807d24c234fc6e3874b0a322c3c1d080cd0cae2a8c52e8e8512be0ffc200820715f60cdc19889a504d22bdc2498e93139a274c4eb8c3f12e624dc24c8aff0ee6011458b8131048e03d449f837104fe2404175897f0625371e0118b130f061de458d8aff127e2c5a69fc519161e195c4e88e928707029c444805d01e2027c04e809b00be0f340a6824f07060cc44dec429090d093e02e80f1013a026c03e824e847b029c581851900c20174444869300462c4c3c38d3f047a26924afc0cd1eb20d241cb83ff15ee0cc457d493984a623541e58a1c849f3fdc4af814c847b020403f807d04a6498442d8519161e195c0118b13001a21f443f8881164e45cc57d852d066242e431d8af707da1a5436287b1160e22d463f90ad079e2baa053c0231626093c58f89111272029c11e89bd0bae174c03f8787001a027c04d885d206a34fc13683cb054934fe0118b13013e026c11081fb054126f60118b130f0e16942d389a5079651e249cc24f163e029c49c8253001a017407585a7285924e60118b1306a31e1c6a2425380462c4c3c3809f01363a32127c07f00fa02046e3926104a62bac74c83a5145e37641a8805d01d602bc43e824f164d0d4603e807f0102146411e825315d6371c930887f22e6168c4de885f001a175c2e98e1b0c3a21f44408b2715f63434802930084a7) (ReplayFast.packedGroup 6 0x133c05380231626024400687790e9201742d3885d12223f6403e405d80462c4c3bc891100ba269411380b10c0a418443c83cd01d501f604f809d00fe01f402f805d1d7634140fa8231134a0f2c19c84291ecd052605380231626024404d800d013e027403f805f0102006c24d8243029209d44758c270f5e206c16090390ef20cac1f3874904620f2c24342758136127476c41498036029c0118b130122026c006807f00be02040a48c2710361de443a87490782363c118414980462c4c050809f1a6d029e048809b001a029c00d849d0936217446a8149048600343d7414980fe017c16090391d2d029e04880231626235464f89110136017403084cf014e052442d8f3104ea1cfc67a8a1d10e2174c057949284eb008c589800d04861d220a4c09b00c2133c04888d5001a052443985c310b905260488fc115ee026c03084cf00462c4c46a8c9f15de012c575839b0a322c3c256800d0f061de458d8b170b16091c8f289b9187e0dd42808fe2814f23540118b130782376c75d88750b9a1d0c1b24091813612b40118b130a322c3c0068081163e0244579814904ea2c8c05387b306fe132c75d83d51636162c4308a351c6614242808b0709c62c5c4068c671213168c55545018b4221721eac2751646029c3d9942f02910dfe28c8b0f163e09d4591809b095a2c0c189c657200509d60a48275163d05261218b2701222bcc0a48b1b1f46107c9f342978d36192c3734149963e1464587809115e6162c4308a3713f205247cb80231626107c93941498a322c3c3228a990a01024658f833d02922c8c13a8243052e2c6c0488860852f2c8c0118b130a32028404f88e510aa1e1490c8afb081e33b2048cb2304ea2c9c12185190136003403f805f00c202443f487eb0f56309c58b84cf286222942078afb05823aac90c40918a322c3c04d84ad146a38cc2c58513146e27e45168d1b201a2c8c13a8b2704862a8c048882b052e1a843578f1511661bb4947812905d606bc7ed429796462c9c2808c93114909d604d84ad1fda09d41218cf484eb1914a1888651fba2c0a0a4cb1f0142027c05387b31f4205247d68b1a8293029c3d98519161e026c256800d010201842c58861146a38cc28484d902921fa43d587a9184e133c29785a328ea09d458b84e3160e1404988427580462c4c006807f00be319c635876d03fe40e468292210ef632720a4c519161e029c0a4888b1eb9052605387bd0f761464587858b013612b44308a2f146a28b451b8dd9201a38cc6458c3f13f220ac0a484030cba4f7c3778b0303060d141cc8d1d15ed052628c8b0f0b16026c25685090abe13642898aa3012201fc03e8a5d0102248448c8c4b12fe0524492931d06221a7435181b10746479413a9173160e0ddc57585a915ee044c686414989b2008c589800d061a0ba45778757162e1dec663412781820d1a058c00d0102006c0f884f70ee5026e04d80231626003412187468137008c589800d01622c1c0938b1f12221e0c3c3877916362bbc58b84e30136090c3a68227052e177c488802316260a5c2718519161e162c03f807d00be02044ef89dd1a3e38cc64589f50a2205247aa804505822bac195892f130e51ec48442978a322c3c03f807d01021a5434b917328f634e204dc127163e02c458380231626003414b802316261e1c3bc8b1709c600343a08aaf0136332478187aa81371464587802316261de458b84e30f062c6c3c38aef010201fc03e8f310e82017c1188017155e162c006809d013601744dc8511008a2bac0a48a11126a177c2f1869701e645cc42e85a301e20534438814e8293146458784e30b1626e42888a1f001a1eac3f492691055049e28c80b1160e008c589885f02921dec3bb8b1b06261d041bf8b27024e185c30e943b07aa3cc4a4443d580462c4c11380e70bae169c2d289a486ff008c589800d00fe017c0408061101a1eac3d48aaf03e60b04195903b125d0c4e0118b13001a0a5a0a4c023162600340a482978e9a090e01189491625052628c8b0f0486217c3c88b1701622c1c0118b13045a0a1c14b8861145a05241898b270d4250ca189c08100fe01f4930839915ee027c04e805f00ba3fb4224836f1379052628c8b0f01622c1c58b84e304862c6c2c5808100fe01f40118b1310be1e44116926110c228d47198511145e376414b82870e8208141898b2702922bdc1b78afb199a3a1c591436f8662114c1c44149810201fc03e926110c228dc4fc8a2f1bb2217c04f809d184a0fe41a381491646333457d8443090d05260118b130a322c3c939864506de19cc377814902562baa121c0b1160e2c5c271802316261e14577824315ee0e74434824f848e41e2121c24f00462c4c3c280b1160e2c5c006807f00fa02041218313164e0f549308867145e37643a682051e622abc5238b2311963b8c1bf8e4c948f333457d933d07f2354a1eac0b1160e2c5c28c8b0f00462c4c3c2824f0486003403f807d01021d3411383d522e61a5ca3243d5801a51ec80c43138a322c3c350946484872bbc0118b13001a01fc1c983a315e60ca4817874d15f6089c1358389089240c2058c023162600340588b1b0f061e143bb8b1f15de093c121839307460e9c1ce8af315d62bdc194811312561d340f89416848702c458d824f00462c4c3c18b1f0eee2c5c3c28aef001a))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc009514990b603a41b3513b881a102c0375137883244d620b806ea263228444e84191b2544be42b806f1b2644d2779c5a10b462f44779888317bd3bce2d0912f10b644c47798bdca26316842d1887f17a144be2d085a70b4a0afc526512d88a60dbc4638391076e4342852c8e3214944ae15f8202a24b10f41c451199876229287dc3eb1e0d43e687c87250e4e272287cc7a90f5e0c043ff8f96a1eb2fd43238be8801b0034a0d50eb801a4eba85cc00d280142ae006940ea15300349c450a5801a4e6284dc00d27194266006940294f3003453c400b801a002a846c00d25a9422e006928aa10b00349215083801a48c26c9c00d1b254166006921692cb00344b25057801a45e254ec00d1539414e0069328a0a3003490a4e23801a388a6cfc00d1b3d413e006920ea0930034845503b801a47e281cc00d2119395e0068e56a06f00348f45035801a45d2818c00d20a540be0069136a05300348a54e6b801a39aa810c00d225d407e006912ca03700348924013801a004a008c00d002100560068014a02300348a64a31801a28c2804c00d2109383e0068e0ea00f00348414ffd801a42aa282c00d0a093fde006904e9c0300347004d89801a362272dc00d1cb535060068d409cbb003472e4c5d801a3172657c00d195d32e60068cb8809b00340264cad801a32b2037c00d00dd31560068c549877003461d4c5b801a316a699c3f507de06fc6994fed842e1cbc16783429fcb00340488011002a004c02093d09fc71f243d64fdd801a19d4338806e9fb7039c0cc819b26c2216c2e94fd185be08da7e7c3b723613f0e006801524a13f0600686c90d96415a7dac8571f67154c2aa85d69f63003411693430e96154ca004fad99923afa7d1c70f0e2615342cc4fa1801a501a7cfc2e305c20da27cec0e3077e42ea7cdc00d18761eaa032c83100c93e5e006801524a52bbe006838d0ee62bbc3b74f918d2a3d527c4c5711eef16a43218ad30c762c7e0ca8b1e9be702ac08d48a3838e228a503cdf30e612676270857f0a2115861ca8247042a1cc44fe8a07199230fc487898d0eae1d641b88375150209e41a183470ac206bc1638189124a26727bac8590ee642fc18282689ecf003433d867f00dd3d3e4598f4f0ead3b563f58ed51bed3d8e33886409ec33d1c2d885af1ea328ec43e8a189e8f3c94798cc171e5721fc5f64f2590fa220c5f54ef9981e21f460840c3801a383466887cf113630ec3eb8195033e030c1958ef907ea0d9c15f8f1f877a08ca78ecbe91106305278dc8152751030e00680c31c1a334461d8687172e1f3c5cf87b30c8a3a0c5ca4f198f5e1ea418082c09e2f00340098011002a26a2061c41f01853c2e3d48f0b0f5924ee49d89409e1b00343fe91250f5a22fc785c7271e0f0bfc16040c3801a221c7068efd12ca1a1c5e0889f033e05fc6768be30f6619140618be907820da4102906b1f95030e4438ef110c2400c1028a2f096e12fc1b48d270b76030c1de8b528187221c5648b09004a030c1df8b369e032e8c4438be69dfb003433b86792516259277cc00d082a25944508ef7833e0d8a774c00d11c24232771ca11126a1a8474746f1879623ac378492d8ada1284297415b801a1494037866f02ce18f2062cc4b11ee03140ad892c9db3045c1c84ed7844244ca768c339066e27ba762c01902393b0e40c88c6963f06f458f4ec187d61eba75dc30705fe1eaa75bc7770edd3ad625e85089d57063c3884e9d82da0fd274bc39f16c53a56123824b0431161e2c384bb0a113a3635f8e87901222f270ec56f0f5137a6226844b24c1371e19184909af3071c3884d3f822a020a69cc1c3017915962b292489a6f10bc7e74d2d885e0de268ec25b1cdd343630485f89a0b14b427b4cd7897a331e27189b4993b1a5c3734c9397462e7c5a58ba115f22df455c896898df2e7c10a8b4a98d3190c31d819502ed2c9e034869296472e8c3da8b9e963f02cc0bb4b1b897a401a58bc00d002248c2589d119178619445f0459b8aca150c2cd4b0f988e190c31d81950aa21a4a583c3f703f209aa581c1c515d52bfe22c937095f71b346d143d789c612f42c583d71d1d2bde6348c8495e700340098015002228ea577c1c319592bae1828091801a0242555c00d0d9e4534009801126b600fc01e83908dcb0e84372451b8e4a146a551c33521351a36006819100dd1a26344806b0d1929d68bd9162804b009453a4a91804a2a4252ec03926b90f663e383d8949300dc8df451b8a365082523c3a3279d28761cb8f00937b02547ed49a5893e40824c3c859215125f654791c88043168401049498aee44aa488c80726fd242639191308e7b1c9ca0846fd901a31aa2e1c3b10df91466198933c87ab1c6c8cb437f85fa488213ac56d28e5090e39e9048829307fc81c40b183e63c92053c0b3263d02860068013002200544f240678166019a04fc449119e3c4204ec00d002200540098ade813700346f440918026472a040c6571a9101fe49b89d680fb103c450400d801a2bfa030c329075225f202fc42f06e1017600b822720ed008e2708c28801b090c04880231626028404f800d0f0631ba006c149014e003403f805f0102017440d80610f5607fc4d283390581018604d80a702920184267808100fe017440d802316260034040890910b9017604d80610292) (ReplayFast.packedGroup 6 0x4aa8bcc0516b62edc5c68b3f27e62f62a8ac5eb09ed544e0e381bf1cf1540e3938ebaa997536400d950329961c743a19513002605cc0e3863f0a4a133aa89c3370606544615c8202aa1f115422b8012a997532ca81d4d92a05543686d950b910a2e9aa84cba5172e20d4597550796c230545bd83a316c2302c60a92631725540e00d84d3099e1c743a1806b0a8a540ca82c1c7037e18faa81c0170026026c0bb82ff0c82216c101550188b6116400954d9a9b2168c393852b0f52503c31d54ff832205da9c5c56f271537ee5ef8c0b1bf62ef2a7ec72d173d273e1ff89cea9f730346028bb717b253ce2718e3091ff23fc3ba54d98a565362a78c15302aa065c07854dda9ba2f7aa6cd4d929e21c749c594f2a9f3350445254f7a46253d61d48360a9e7022c00d80170c7e05dc03584cea9e353640458c47002e006c26a806b02ee01b431f85771e1553be235846710a153b61df9360a9d7305460b8bcf06262fe2a74c3c52395539e6008ae1164230245af8b910ac22de2a72cc1717ba1a845fb54d1a9a22f52a71cbf10d422f5aa70cb2515ca2d846018c0b16f625a45c954df98222f643508bf2a9bb2fe45de8bcf1816195c79b54db97f2502c5e754d98a561cf2a6bcbdb0d422fd2a6ac31f05c9534e391885ca9a31a845f754cf8036133ca66c5450e79532e623873ca99310640374c45988a1fac38f89e4a98f0e4c1cc838d26b553166168370a987506ca60c87d15e552fe0378525203552f619587ab0f961414a5dcfa11d3952e60e181bd07ed52de0de80b3024152d626c84e328de302aa59c157220a013aa58c33907ed27a62d789e8a95f08b41de8368a7c3215c38b85fd0bf615cc9f054ad839e1bac0d88132a837004ca0d54ab8a96154438a54a98f6a3bc2a53c319294b111424754a3864a1dfc15254a198ba108433c866d14aa10f40b98489091a0ecc0f4549f884a1f8444f53f986564fe2a4ed2d506cd526e2eb80bf24a947ce33991f2a49701bc918924aa9332174196832f0081525e42c8364a92b1c5c3b687750ef609a208ac5ad022a1802a49c7170ef652461108cb6a91b12b46954e2da01a38cc4128e2d0a115226303947901ce174c2a890092116521e1148368a90717e42fd84f502222c5aa40c915008d25364a68a2ca8f7060c4de547981ce49728c1c7170ef61dba0aec15d230551d61818268942f1b3c50b5473821a02f250bc6cd01211f1602d8a170f8951b619a83330901515622d86c1118d51365af93919686303c8888bf6a107420c36786cd154e22e445a80631556216404e40638d9e1b349c8826700c62164199944f0ee9018e133839100c617dc4845391866a00441338ed8a1074e448418e4ca723005ca03939108b2116c9cc5391a80e0cd4463876b1db1420e84188c71d8651347c2944f0c024c0442d803f0721420e22c845b116e4e449cc9083010e1c84a2a83870ee9420e8419386a8d70ccc041546999ea22842118d92a8cb044ca2ec3b3071d02a640580a8a8b7116422d801481d7175484f80eaa8b3175c09d85d0a8ab00542779300a8a7043c1c7544f89e60102a26c119262d018e03183911db24c5ca1fd349286200f2031c45b00c550f61db804f029d5086a079420a8772bac3b94c1f8e2e307aa00c4f5088e1114a005433808a1312a18c4f30ee950be1d89242a85b10f41f85427822e4d22577caef28c5508e0cb81e8a843071c2bb83072837004400a8a18a82307149f2540f8aee071c1838012a80f045c2d68600a7cf4f9c1c65403888e026c19483a9088a2c5c1c6540180264e629f3c77527cb20444078b16a7b3258c48e53cf9006236446153af8a5a3c62848c329075642429ccc4f309ea0044020539184ca1c8c00988170e054e3600a8011002629329c4c3290756490a9c3cfe5013a1d7c42b8600a06f099c81b8600a6ff10740f453718d9a4d729b7c19f01d94d7640988c6a6a301bc26685d0a6931c8c390803ca67b41dc0768069046537361d3804510d23734098532985b20c9a98fc6111ece174a98ec22706c94c5e40b8819162d4c46027861702a54c0680885ab0c014bb622988c682b71adc0ad52e58792079c0a852d983f607d415052d5865e0cb450c4a1d98fe3d6450e86570cb2195410b9384a55b0bdc19352a18aaa2384950848d0912066c1e6806f05ae0fcc1f78c4f036a0ce43368178a543155416e806f21620bd43e48326a5170f2c244848b063e066c03742018f5a1ea410082c0a4e30ecc6d35269889a22fa929d3d910c1494683288bf10122c5a924c89b2491492e0718362a4930d8c0718e00a487097c1c65231883a106c037522ba0c24f040ce855300dd4886910863ca447168c73c92218c7605b490bc52500dd485642b87b1241f2acc1bf52018b5e16c44f24dc18f1a37028fcc6050b8147a620b82ae98a723346294e21913e2274342908a993b191c25e8e211939476e2a287aea397087c1b051c9914222743ef908aa33b1dbc8ce8772a37f238482b517f8f663b728bcc8d922f2202c4048013089a45fa8cbc8150025464615d8012a2f322f445f81c70d7e112c0095175910e2f428b7c8cf20ad458e36988c69de716842d18bd11de6221c5cc512f910a2e62422c4f70ee9171e2e38425084e44ba2e3c85b06ce45242e38d9311491c3e422870ea29b0fd40df8178a297)) (q (ReplayFast.packedGroup 6 0xef41b255f582ee46442bb863eabe71ea418087aeabe30e641d28b2caba322145cf55b1ab6257443c555ef83fe2172af6c885174557ae4428ba0abd321f4a0d55e79c82578aaf2c81522a14c2e3da930aabc70044579801313c200743da872cabc32f345bc8ea51685577e044881aabbb224c4408b22abb722045d155d9902a0ac43d555d782e2020aaeac31f03fe08740fd82e508ee0a72a35c33528d55746599871f2ba24a3426895a70f523d8c035881103825552ae9d0e30e3e2ccc78886cb116a1bf43d582fd0139574638f8b331b7e1354623806d0f5e4a1c8c88f18ab9f206412e8774ab9b08a41b055b1ab62362426955cb8b46134aad8d5b12aed57264428ba4ab8f17f4055911cab8b1c9c8c887aaab870cbc05e55c18e4e0ad43d755b582ce05c4ada806eab7f091c6d055bd8c7656ac32055bba51a1e3c3fd8f40ab730f6c8a055b791b222faadad1ef010556cea7f8366ab634a34268806b00da236478655af97ba30247478bbaab5b0e2c1c4803d04c22c5aad5c1c129fd1d8642e8761072156a65d3842f17214c9e0ab8acb264d569e94684d10aa218eaad2c21516f1568e3398dbeab430c744285555802205da573c6691b7d0f6e573955707b50f7e1e0836287b70f6c57383df0aa2567caaa87390e861de495b8fdd08865632accc5a323f256642fe55938656564aacfc78309a10f6e57383db2aaf127c24d85af0f5e3aec61383eb0c86071caab559d97120e645b85591856e1ebaab9cd49179d0f6e57383df0aa255cc7ee959107b6566caaa87390ef65632acdc78509a10f6e1ef95730ce6564457383db087e11043c88b33298556663618b16ab2f217419c83372239565639c885c87b70f7cab98ae72aaa1d0c39c8fdd0b460f6aac9c33704690f6e15b885d0f5620ec1ed559188862b9a675cbdd16f22e446758b429c2b1b244098e149b871b146e152b986564ae2ac7c06f2b1b3aec15b87ab0f5e14ac40d53e998ba105c81d43db87ce0f6c1724ae787be2b9c39c8ebb27d2562e00d94cb1292071c00a5589aaca400ca9c512fa25e2f7aac3c6290f5256162bb881aab0717246e853e9a7d20f7c6e886732aed5606abc8c12aaef55dc912c881244955f601d829caaef436c5d353e995ce1ce475d874307be1544abe94cb27d24adc2d186750b923f7442e84492afe11345199576aaff23546ed557d8c5222ec3d453e987be532c9f4957b8cd23742abcc88117494fa61ef94cb15ce1ce475d95730b4619d47ee93e908921134519885d2aef0cec81695759b320042a77c73916661dec633880d2a46344c3ba53e987be532cab98fdd0b9e2b9c2d187391d7615449f494ef2aba1e42a77cae70e721d0c3fe87a90f5614ac16a952129de0da29f4d0190ef62034879949927d1532e2d794caaae737441ef55719a92290a931c39d24c555be42e90f3065e020aa65c0190a5a532aab6c8e11cb555ae90c8ba8aad319bc0375567865a0cbc88e5565972e22145e75563833e06841b3550581165412ab0c3ab2a55557e5cc80fd165d557691894aeaab7400c5cb54f7865253daaacc2030109550e4678e5a95cf0f7c57381c70c52550caaa8c272aaf15dc00a555587be15442684ae795ce0f7a519c2b500261c9c5194ae78aa2135c94684d10b4619d4321801915cd553e9188362aa8f097c3ba551391d64c1aa82c08d08b9532e7608642a5fb238467751db91c2375a760c19515cf06fc0bb43dfa9962b9c1ef87391d76476c76084cb2a2631b497e95411ea131b62d192fd117631b43d552fd8b4639e41f4892ea3b749cc20b841907ba476c0374ec19d82071c57383df0e723aeca8295372a8d3b0657395371d814ae67d0836687bf2b9c97e85a32a9e229420b841907be4ae4037554faa0a4bf4573954f2aaa544c9469547aa8e15dca609420aaab2b9c183928d2a8d554ea708c10aa9f554497e550588862b9a97ecae72996311ca8294491d824bf4aa38577002a134aaa3c7a90f5a215c1f58640a5fb0c1c61380849d8318ec31f88571d812b9e5739547099a53e457395470996532ca8987391d76553c4a4801125fa3c5aaa7cebb1cf2292c0bb89a90326229497e554795ce1ce475d94cb2a8e071c4a480152471551e5738739299627a491c4a4b8b62292c0085545837e020c2d8863ca47354dcaa284ce95cf553ca658ae72a265544aa38019002215dc91c5547a9962b9ca8985a3251a19040bb806b00d250d478c5239a472551c26855518b464a3431d554f860e48e4aa1554d982a552e43e8c12aa93218c5c4839f16752b9e62395052a862b9ca8c863b129215dca25954780da3c2a573cc4715ce005432084d510ae55160368f18aa870c1c8a88f0aaa8300442b794498b625122a9fcc152a4e218aa9ed2311ef30cbc7bc553b8c0217e430680a6aa732e944428c1488d311ac23455378a8a126c2675535a44a2e9a76fcb831dbe2d42531d23106cd00060008a62a89b51345dd553397323c8459755319476290c5158313144d54bea1485d31be60384a96d44f0bf954ae1948364aa5331bc5b2552797260e645bd552591d633baa91c49909ed54862a58596aa3f004400e4fc7982a3f1c5c9551d86523922a8dc6c90c7654662d785b1010d2b9e00a801115ce1352a81c8e510a153fe05694fea9b316bc2d88084a9975364a6595132a06) (q (ReplayFast.packedGroup 6 0x1d0c266902f1f420aba1add6430f15095666e85a30ba6038405f942902c60cac1ed964504aa0d6c3bf928d2b4e4a1ca8496030ec258fc51389fb13ce27245268a3d01fa3732b1fc6b32c7d0d6e1ed816319ba384c12a85a30ba65914070928d0f26569c94386b50d663d441958723043e0964a8842558b46174cb2280e12852591c946878f009a569c94395090d2a1acc12a8a2713f602144f389e5149a422407e8a3d075658aa12ac32b043e004c15c825506360fbc1ad829cac8f1e2cb22c0e92c870cac26696419f420abc0374cdd9ba23374269563f86561c8c00982b907ee18d442e55e7944e021404380832bcd58f60b986b70c7d56b66ce83af2c4656b2a88d51100253f6635a90e299bb1d0c0b183db1fb25124267806b065610249928cdcac771ff4a5f56398e7a021cb1956378d6658ce3d495f31035568e31f952187ca1eba7ecc32b0a8a311c7d0874307de3e9495c82b70d19058e0b192392a42568c7ec5603ac46047287bc08d21ed580609b8486ab63168cade85d2ab07020ca61557b84ce0e22ab3d5f9282d43fe87f87a8a473058ca9092390ce63f62a90d1972aed50e61e681549f4f57cc9d98fa6a473058c3bc87830e72465c6e89238a32f0f6c0b19439232e5482649cc9316c9273e3da89ceaa7b1e8442e55218b464a3426895a700d615447b186cb0d9256f4aaa85d3102a21ac45f549d86520ebca95885d03ee2b1a8cbc1632872168c1ed87390e86133442e88d5118222fc36586c92a42527467791971fba18a4a9e5517aa2e2dd2a9ed5f32b82004419d51978b46174c0579197067554866ed83c1246217341b4549d90d621c446088bf0d961b2440a962b0022004c19d543989a6058c1ed873911aa230436586c92c01443eb018bdc9c330d9c1b083c701d9313642d8641250e40b24adc8d31899058e0b1895b0ce637424adc1630aa256c43a1895b0ef637442e786692ace5484ab395b112b61ddc0b18dd10cd2173c2d1877b2b0615443228743095a386490c956b172a2d2c5ce8ba316ca463c2c58f5d146a1a543508e331732443c2844e199c3254f49188a63293a0cb45268a2b13f650e400e5567ab62256c0b18dd10e720f6c871880d159d54865d292192a7a298c1968a269c33559c531495baaee56041ed81632af637447ee895b0ffa236498388c30ad254824adc3db02c6560cad8957b1ba22cf42e78551095a256c3c84b3d9b8642f42ba84f892b71914aae8861145e28d46c28e33191658d4aed895b1d622cf41ff8e1892b758cc449881f11022e545d0895b173158d66048bdd181e2fdc8058bbaac6722045ca8ba12c63299c5cc557baaf6058ab17c10f162d57d68018bccaa1316a4358863a82c758bc59995b10ef6058cafa889d114a0fe439c963129f2107c210842308ee15142668f190f5e580490c801703fe588c5b280f1204a4c44a84563191ce2272a36d46d10b958bead881632bea229439c962f0f0a48e42668d40ac5f39743c8562d9092123ab15c091162e0e3ab14c57309f1589e68591e4816702cc01e5625974e2e7432b8b96ac470714b1154d7a9ae3052b11c1bd0c7d588678b961f91022bcab0ecf17108f2214a0d429b908e0a6c246561b81ca174ab0cc0e5263d4ece29593b2ac2f0ac418b82e4a41b46449065615807a00fc4a55613973a1a845cc561186520eac1b0560d972e22045e655f582c655daaecc881182d575636f882aab73220460955598732495291cd537099e48e43d487af2be601ac00b95f50116206aa7dc52b0d6618ea906c7ab15d6556440d4ff395d60e3a70ccb95173a402c5d04b3d96ce2dbc8058b7295432f5c7908b3c82c756c4aa18162859320ac164882482c70f6c0b186cb1542438c70c85a30b52230446d8ff2a067059c0374ff3895a3fcc6098c0f17ee30245ee903317753fce7f98bb917ea301c5ed8bcb181a162c271940b1a5214227f9c861145e349c4408b9d28162e5a758c88117313aae758875a9c33058c365863d02e2020c0b3920d0a8a01bc1ed95b1154206f4871808b0e7212b442e88c10f2213e456988db1c325752550c6cb2b71058ead8873907b6058c2d184cd15421ad473c8ff318721664a79817711b63aaaa79c01102d657640374ff38d6a235c7f950b7803a28ac5268a2713f62794819c8610b16138c8194aa1ac1a058c2d18c392b6213343a1873907b612b442e96112c261b1445a95232b8a1eacae987912c2a2a840578011216e174c17a861d07920a7470cc04329f638646098c0917ba53cc5dd4e19aaf2218451a8e3311022e5470c8b9c954300fc042803b06760b0418f8aa0ac2b406419a83b11b5d584e2d18c391cf2231c87194ff01722bac40a879100262c5caae894b0675584678888c1117e1b143f4881500223f04009938d014227ecb07c8611a33138c68c560d8ffa0f6cadb4929832624a2b04c28d090d0c4e5bf8e8f1715058e1ed816307b612b4b0485b126d20c4c40a95c529b10c4e7e1801326662bcc1898a4284c3216c13083909cd30674734560b80d205ac04282c0ac1356c439c8c392c01581e0668e38ac0b45ec586560397a6195c5df5601aa6e48e4af98012a7b3122424683c9189d08669ec8218abff38e40c59002abfb02744848adeabf72e4c7908b44aa6754cc5be55f9815600f2ae5d5d30db156c6ae595b0abef) (ReplayFast.packedGroup 6 0x18ec31e922129de32840b982df19ba54f44634cdd8a8a567c29581631ea21c9c66e920c9b2b3f642bf825502c60f6c83d8d950832105c44e806f119221ac46f8545289253326cac3db02c641ec75586951fb215fc12a84ad20de256c87286c52b4a28ac4f28a4d003a28ec6ca89e10f6a1cb44fe8d1f211b3a3c4fd506f87b6058c83d90f9251a0f6c0b1907b0afe095439c87792766580c4974eab9fb215fc12a81630f064a34269864107ca1eb43fe8837211a3aaa7ecc57f04aa058c1ed90cd1fb222948378c590c7648840428087056e359475692b990361de4946506f9fb20f6c0b190cd0afe0954837895b21ca1b14ad28a2b13ca293400e8d95251a1904823885907de1e8c9b650b787da1eba6cac4ad0e721e1c4979005139227ec9ff858b09c6091c2848d95137141be1ed8163219a41bc95c5047a08e1eba837cfd907b6058c866857f04aa1ce43bc878727663e9ca9b85450c6e0fc41f98339202e0adc15e80830db201bc193860f25de23b47344fd987b6058c866857f114a41bc755c57f0f064c2a2bfceab04aa058c0fb83db095a56847ec907b0afe42dc961903d289219049438a2713de021404383e52a5e218c3d68a2f1036374c45a889d2bc54b0e25695210a8a44dc83d95ad2b4a579a85bcfd90afe0f6c0b195a120f612b485b903d114a5124af350b79d563f642bf83db02c6568483d8255095a4ecc85b94492c661ea445a88a72bcd42de7ec857f07b6058cad0907b095a18dc45283f10672579a2bfc3db02c6568483d82550afe42dcacd8545289219041f287ad0ffa20dc50c889d27a541ee39e86371f2540f642c8637207915fead086951d5609540b181f707b612b486690b72b3601ac036854528924a1c4528a2713de00fc01e8981133602144f289fb1476021ca978863146a28b47198d1f2ba621641c88a3d10fa286436286b5271a28ac2719089258641ec284857f1929574eb1d95e8a19b0cdc86650b79d561e3c7ecd5a11d5609540b183db095a1ce43a193b31fb21e14ae995210a8a44dca9086371f2642dcad6d5210c6e3e4c9d9960307ee0adc15e806f033a3d44ad69540ac070ce41f09169810a45a2ae9d2732c7e572c85bc6c50d6a569485b55cbac0658ca7ecc7430e725684755825502c60f6c7ec92732b96574cb1fc337057e43a410155d3a766574c87c96038c6e3c0c1f855d38ffa1b2c36295a50f5257145268a2713ca27244fd863709c621846fa8a35147a322c75f4fd98e72568412a816307b6572cae995210a8a18dc7c991371fb15486a908640aba7095439c93b302c61ff436595a50f5657140428149125d572e75587909f270cdc7c955ad838a02f2ad2c6cb067205d48fa9540ab430954ad3816304aa488415b87432b4a5684a6a55a582c6095491082b70e721eac3a18eab2b4a0b9441d8790ab4b058c12a95a188164882a98c80b11b25682a97c03d007e0e4c1cc838f14793aae0b183db16660cfc7558337057e004c9dec17307ed3aae755871f04aa058c9de8d4309a6120442e54ef84aa058c91094cf882e22929ded0e51d564c2e0b192b9a51a43e6a248f50a1cb2ccc1ed95d3101a42f427b4eab84aa058c755902f866e24ba755c1630db609540b1833f0e3e40147558fd9925e3c0e19c8f509d570f6c40690bd29dd3a962b985770ee93376391951104c6004a4a7c2b3040509562d184d30b4609541ad85b10b52216c42b816307b612b43c187872a6e1cf43d49639007e27ec01e9201149a00744e487e912b60e442718a2b277a162c1238eaa86b71de426942afab4a2d7a12ac5a90b460f6c12a8617129e0d6c1578fd91ec1253e0b185a304aa54dc2d486172c7a16c442d885703ee0abc51389ef007e27ec01e8085010e480452694c709c6219c51a8c8b1e061ea212ac5b10b46216c0fb8163095a133ca9b806b01e2253cb1e82af144e00ec52189ef007e00f40428087298e219c5178d271d4a09524a7c35b0b62168c25682af2a610d6e36d8162855f168ca67816284ab253c4f341f782c60f6c1958cdd03ee15442e78fdd1f42439495c41f799ba168c0b1832b07b612b4709825506b60abc81785cd0c0a21ac438928d09a2569c1b2885d28924a1c03681f7046627ec04289e11476021c52690ef0f021e2405088bf003a138c3f487b5136940be0b18cdd0b460cac6338cdd0b46174c0709429055e058c12a835b06560f6c94684d12b4e3d8c87c930b205e43ba985c6c309f256b405385fca1f31a542d192870ba60384a148e1306562cf4364885d2b5a1cf44fd89e1147627944f38a4d147a138c8a289db13be374c645930b1d7e00743c490f8855f337412a860f25de03841ed895b0b46058c1ad8e13251a1cf47a8425582c633742d1832b095a09542e682af251a5124633952eab770cac20494ecaa5f1e3c195873d144e2784546912d840a57da157c743099a4ae212ac16319ba168c157835b04aa1d863bf95ba84ab33742d185d304aa0f6c0b182af06b60384ad3928d250e1e4c848873d0082021ca9795ca86b70cacaca42af84aa33742d185d301c203a4a14816306560f6c1ad82af0ec21514943863b0f1e1a548178a2713ce44b4a66d11d21dd44b64f28087010a27ec01f8b3d0ffa4e3484480fd225a28f2817c16319ba168c1ed85d301d253343b0c32b2c810abe1ad832b0e72)))) (q (q (ReplayFast.packedGroup 6 0x31649a683f10c863f74a2e81a10a8e1a4a1edc1630f0a1d8438c8d3d2436506caca87191a7a486ca0d817310723e4c1ed483988561144a8343db8e9a2abc1ed82308ec31d8438c878502c62b5c195874d045e55c445184131f4252fc29288390aae189c42e4f03877e492a56bc719243634f456b8c490f5e18dca6081c71f263c0c1fb47618e32486c69e878502c61d847e195b32b2b0cac3a682272b2955a60e19568ab671c6469e921b1f861d340b98aaf189256cc11884411f2556ce16f822507ea0ce45134fc380223f0a3b0c71902c61d843a68227065655c4acac92f2b1316bc2d88082aae31c6490d8d3d298155a60cf80bc8ec31e140b187610e3221843a68aaf2ab71eac3f48a35191621f4acd53ff86624ffa90dc8012435517633595688ec31d84a25c87d18111d864308a2d187e1e140b185a90e3234f43b0874d22b20814557887d0f562d7c5bc8b911002091c6128af306e20fe40b9842b07e5501e30081110c3d48e613a8600a32f005458b92349a7b14ac3ff87a899fb10f4a2e4c478ba234f42eb4761a8fe1c6c38e8761280e2b9a498d34d1fb90906103824112612c9e0368b2695cf0954300476184ea33f402043db85be0fca12ac71b0e3a00f20b1c1f702c609542a891350cea168c3bc928d15ce190c3b084d1003205dc0da8fdd07b6312416a82d12ae51d860fb816304aa154489a85a30ef250d49468ae72b29058e0fb8ae707b6438c0b144d58b5e00540b9864282c709540b186730aa2311c26b416383ee2b9c12a855107b6311c26a8163003216bc24d8643032a05dc03781b518921d8416a82d109ae19a4ab844d5988e4a3426a81f704aa3f7438f959089ab311c12a855109a9311e12a83db0e72465c39c8ae704aa154432284ad2a6e133c2d78643032a556cac443d98aa2135a0fbc2550aa207dc1ec84d689ab13542d78ae7161e19bc0378c47289656421ecd2392a860f6291cd5b32472126c2d7801903ee2b9c12a855107b6190c0ca817700de1a4c0da83d918920b5416888db09190f66ad99239093616bc5738643003209540ca817701161ce4b1995b32472126c2d78ae70c86006412a819502ee06d40fb855100de1d0c1ed83d9184e312441d82d50919574e42d862f269956ce0fb82550aa254dc57384cf0b5e190c0ca87392ab756440375045969e091c5c041f795ce0f6c0fb90452ab556568238642aab72b9c12a95950cea168caad81630032126c24f864302ee022cb19555b84aa56541ed8fdd2ab60adc624559583ee1e0c94685a315ce190c12a8551286a567c7ee83db184e3124af987ff10760b5400a81b52ae507deaca81f70f15566e5ee8bbb14ce3022accc7fd184d565612a855107b61ce426581631fba0adc9ecd5910c6253aa0fbc3db03ee2b9c8a041f783ee4f643c5555b8ce63f7415988590e4e4d340ba8f50a7b307dc12a8fdd07b61ce426581630567564415b86310a560acc9a6960307e507de12a955b0cd23f742d18ae707b607dc24d849f0c861e3c1918c4921be0b549ec41f7aab609547ee855107b6058c0fb959b22760adc86682352a41556e12a83db0e72465e2658163232e19cc7ee87af0c620acc781934caa430c8c89d82e4a32f0adc7ee51358ef2135a6dfc78309ad2b9e8cb8ae70d861b146df913504aa18a42a884d70e721de4b19519784aa36fc57386290aa2465c97894352be65482a75d13b07e5465e12a8fdd0d8636fc315862707b61de4aca84cb1c36058ca9082b30672021266ecb95173a3cdc5d04ae795ce1b2c36482550c5215448cb94eb2896337426a54eb84aa154457391970d961b2431487390e86337495b519795ce09547ee86cb0d920f6c315862929d6465caf28014a9d74d3442c95909caf238472b4ae784aa1544a7584d715ce09547ee955b1b7e127c1ed8c4927160b5416886d9037655ce246886d090d556e12a862b07b6556a573d4eb04aa18a4573849f2be64db2a75d1351b7e095431487390ef253ac87f555b82c60acc9a6833921dd53ae6df87790e7244d412a86292c6d44d66df82550c5215441ed87832b3e4bc4a1a84d70b9244d4a7586c72be6566289ac8d1226953ae12a8dbf0f06154426b86691fba50d4acf862907b6309c624938b21be20ec16a91eb0db141ee18082fd0ee9050e0a184869b7f36fc24f801b04aa18a432283db095a31249c595f326da005436581bb20f653ac78c82d505a212b424383932ab655cc60a555bab922214aad54eb8d96191415b8c5d29d621f4afa8c12a0f736fc12a8629093e57cc9c580150d9606ec9b68c4907b63f7433982d505a241ecab8c8f1091941ee6df82550c52127caf9938b002a31247ee82d105aa06ec1ed90df09190ace19b82b307ed36fe12a83db02c607dc3148645095a41ec6df885906720cc476893ff0f5e289c1cc82b71fba55c26dfc62b0c4e0fdcaca82b71fba36faad0c8d5091a3c8c45f553d8d861b1c00a55218d8e53be3029598a6db1acc35b8014a6172e1c32b8b80a5870cac20483c1241b0fbc17a8488a26b1b2436588bf101600527b9cf732b651c3e387870c84ab095424f849b1b2943e65b48215169d439645284c7226941beae787929fb303f41ba4eab945a347cad745698ad215dc4284d958b5e4a1c9d98cddabe600522bfc8d120c909562bf825502c60f6c7ec8d9518b2) (ReplayFast.packedGroup 6 0x6c42d1866903ee5a8c43e96a59d562182b51c6690b464caab50c09901262c142718510ad3f138c8a241f783ee4a349aa8504ad3b21f45dd569b866210f4b30d13b2cc514fe29f954aa0bf1654b30453f8362207443e8a9b164230045dd8bcd20be12f43cd8861059a28bc6938c832bfe14fc3e14d399a72552aa39c0db28e55a6625e8966acdf59bc321567f8b46174282fce412cfd186ea2e870b0e22078c0c7905f0c355a5e7ee95950c7614943469394ad2b1c9c69e9695002531e61028c78a75f006c39293aead2b2004ae2569391de355269ccd392a195a46392852d09563e0480d568f91022e72b46c21d056a0b92b45c0470a255a261e481e709215a1e392852d156534e634a81b11a721ecc3e6922310c228bc6e9887d180259fe5dd8e9117990a6e0b6945d053606643884d39836234e4b3dc87d1801556e292873c9a7359b469c869524460adc036967f0d2a488c15b968327a6102ca2f4d39acda1a54aad967b1a725a2491055839486195c5154d398d2a5a0cac182bf057a5a2469c86930a4a5a1ab44c5a910fa539269cc19f02da190c29593d30ec30ce43b08d390021560e34a96832b061a4c292873d0f5e215cb43c64302ea4f4aac1c16d03420fd4a2f8859066e34f490d9582ad0b52ec29287aead071c942968d3d2436135277bcef700dd5a060b68642a9770caca5d806eacf72c9c19089e9056e01b4b3d567f843a5482aadc1630d2a59b4b3f945d2442215c2d488611ec20afcaad567facb60adc1908c492cf559f6393921b002559ee89d828905ca517c102821d0f3627eab2dc5952cb559e684588a0a943317419194a0acef16a40ba83390ec2366c1fb86c7057a004280fc727066e407ab3ac73d219a149489d567386721d82b38c26b071d59be39e8175144d59b60d8878ea4473f74911566b907201ba7cbc0111f2d59a62ad8754a993598c8f494c8accf422c45256659f420cacb31c3f107de05b4b2e5335910a4cd2b30c7cb02c6596a55bc725156d597e29f872cacbb0adc037565b8f9614943358556acb300e401b8758acaf317491056558a4a155a7b2c4ad1eca07da069c2d301a5594e25f87bf0e59593647188a6aa0f2d5c7ab8b888567500c1c541b1aa0e06c4afa8e5b11ce1c643e782b30e9a58dcb2b956aac6f5934b295507836257d4b1b87190f9e1d34a839657174a29e4b2a9218aa0f57d40d887cf0e321d34b1b95072caf08841158f1918ba594629294f8aa0f57d40d887cf0e321d34a8395b32c6e29e4b2a8aaf2ca21eac3d785250a5653e440d864518ba19cc161822510c257b4ab28085145e28b451b9219066a349c68f89f914e62d945ce9025173216ec74586a1244e033c53a5655883e594e1178c5d24e5594653c87cf0e322abc3d587e910c228d490c8c8b17422df4b27cf571695593616f87cf0e32089c84585251e31592e1c99643228558de0d887cf0565541e0d895f50fb20acca8387190e9a08bc1138c5d1e3249cc292908aaa0f06c4afa87d90e321d34a83889d20760b7c62e41b1ac6e305c0d8964991022ea290bc7190f661ef43dd874d18960884115817f242e3c62a5fc7190a5a52fc4f496478c86065482c5051845a1c64828874cac8b042c01e556786521d341b2871b0e3a559a85cc7410fa242e2b21c0e306d130762d18c1ca38356547ee91c096ff2d9c1cc8b7eac832da41cc8b80ac7f1c6480c48398b4603a441c563b82d618f2b1bc1b12a1949661d183a7165509161229258ac072d2c1ce8b7cabeb1cfc0fb4fc7874204c20d8c2b30e821f4482c8fc70362572e0b695ada27650b27e3c16d06563e84ab183f50f3e3f1a0d8c2b320b21f4c3e895ad03625532971c58b25c506c60b687b3227606c414d8fc70f3e14aca7593cd245310fca614fc78c82216c1fa82bf1ec10a6e910863f10b61e7c1fa41b18f2205fc322819b0cea517414488f110c20a6c5178a2d0856110421f8d271b0a30fcae58b25153e2b946058c17177a2dec5c9952718222fe4a0d889318ca3f1c1b88f5d0ab210040d8824d049648a2ae5c87d2b96579e5bc83991721572e43e8c091776303c5fb87eb2b95579620582d707dd572e2c59346ab5b1f1c159542d866250b2acacfdd1cf155c63648e86aad32eec2718bdc9c270fa429386428b23202442843db8b222142159c16307b61c643a68e1327d2541cad982b318ba49cc20c806f0a4a5124b1c42b38e320b7cac682b324e5541e38c8785106e08f29f4d3e91139517e19c945e9c27384c1178c5c87b7058c1ed87192b5a5654ab495b3143216c4a83938b2ae23aec0e3941aab6716bca5f5595ab2a4e2cab88ebb038e3f0aad6c719066e1cf415f8ad70a4a14ac3d5822500de206c0b68ebb1f255656aca85af0b62289aacad4bf2a0e289aab4c71907b655a49c595711d76071ca605571a71658cc29686370c6618a42928f932b5a572aab4c71907b6058c4308a3519163be443e8c090fd61d5c11d95690b5e16c47b09639057e14ac31c9570aad31c64a5f95072c7228ec292852b066e0afcab48202aae33e4c3d58ebb103555a611287ab244201bc40d8ebb2161541e19c81750ec23164321958d1d761494295806f2ad20042a5fc52d09561ea4925c5752c652b5e39e82bf040614ac3d58305103520e67ee85d68a4316bc31e863b02da1484037476182ea)) (q (ReplayFast.packedGroup 6 0x6c4b8695f510821e4490b8861146a322cae2881510261fa4b878b3d2b3657d40d88813102a21043c887e91102008c0d28f16967b06c42d491972dda591c27c94071679591e29689e92c8e4eba90bc5a32e1e5a5a011c881266e29cc55c8ba117462be45ca88610b1628d48068c8b105620943aa875705d2485c01155c5ae1a57d40d888412e3a5c5c27e8ab72afa1e42a79d5c529e60212abec8bd118e1134225846f08d65c1404d801300221d04abe5717836216a4b8b571d8e32023429597150f621ea416081ff0fa2006c2cf8e15204a13eab8dcaf908095c6633a8fdd20b2479c16987aaae2f42f4b76844b232d5c562958ab2ae274164b8257118892231ab87c22b23cd5c36420878aade71134b7456ef91820c1cb7756e18a562b6aa2ad45508b22bcab3ec2c5104d4e86008801327422782b39c3bd043e0da2aa7c3bd2a9d59be4408ba0a7db0b2c9d4c189080931ee2928c7aa60f0ec4a358388a283112c2268af2a0cb0c7c2434d5180d6155477f4841836241946a896e103624ea46a890651082450438c87fd0f8e4c1a420d3a920ca06c46a895710362450442088372cde1c64983d3ed2d061eac7e182bf2a614236405844b118541969d481b11aa2450498386950d921b2c3628861145a347c3e390652cfa42328a0c7d922814c1e9d48d5103625bcc3c287190ffa1f1c9f696830f563c3415f93072a624e3400880a126b621844fd89c909c6093aa98c45701064fa62d89672a60f16a46199196a283232c9f44f0d8e3234f26a8c1b122821ad49d486cb0d925c3438c87fd0f8e3c346a887ab2b8a4c1ca9882c0ae1b23640d855558c7a1c440da818f2aa95c261178fdd188d45060d89141275257d4b8481b0a08b41141b88b80ae1749841ff8f16ae131ff43e39704ae0f39e49ca81bf29fd5c1638c8ebb0f5602c43a6570398ba1f849cb56e19f824196b70884120c95b8615e880b08aa486cb7087acad2314acb48566f908234f442b852b2d0659bab80c44d089655c47e156ff901622fab7ec8d92ae15bee2828d3cadf31a5437356f7962a5a8457e56f5802600544f056f388a64502498c62b12615bc622c88beaddf116c57956ed8d8a5b460e181bf2472190a9d4c1b10ffa5b4442087c90eba4ea2b6bc6b50cde079438853a983625b5c45e86c927525882b75c3c9091d5ba64408f16adcf115480f8084aaa35544b72c5a30c7a53fc2eb56d183621ff43c796e511b20c944288f0d2da235466a886c90b2d3c36035806d1e193656392852d1b295b963ae81b0adc71eac42c83f6adc340f48a0483980d220e2846c011002a4232b6fc4432cc95b761e1815705320da2846d38d211a0282b6dc89311025892b6cc6c511793c36786806eadaf113436588c2956f16bc55b56d588ae543c00a801114855b4e086803c9e1b149478648b9917243ec32156d18ffa1ad4b67c8d711795b36645900d0fde1d5c1748826ad9729d42f047338fde207c3998c28ad930adcb5e8c4914315b1e0638a90ad8b56f49ca56c3987619e462d88a0ad831494ade56bf96ca0e9459756bd856e517ab5dc677226e227ab5ccc5d112a0c7c24456b785fa07e413656b582ea021ab59c67711395ac607292eead5b345c6fb569586c2216c77ec41f06c20da4196841f114a1f5461d87d71dfa0374ade852d1b513bf60b68a41297507de77e8e0c836306c40fb878aad232acc91154738b4605d419c9472acdb1ed432b8861295228bc6938d850b760d0444949ed9f3e3f72333c05b13da199aa06c39906e543f60cb819906c5087643e8bdc83ef397410e81b103ee300c60a8c1721fa21845178dd31eca436c60a8c031816305c5de8bf910c228bc693940d179e28b468f86952cda3a3c5ef566d982a218451a8c8b0d861b1ca0d843f2d222004b3b901f143143f60fb8c1721b659b40fb821d0d661adca0d831b182a1ac4477843f21fa219c1c9848f0912079c2048b45074a2dea87ec43f177a302c5ef84e3146a28b46458c3d1bf61fa411d90fcab272394453849103c2380210ece5d03ee305c86d81f7043a3164b4a89e922762864a90c7cb2ab508760fb81b12d622f3c7ee867108161f3415b968328be5484b568a19043a564c1fa56b18c8a07dc0d88c03182a2184517969917795abe11d8da0929f0cdc4a756ad8c6205d4ae08a18ad2b31644f48a19057e0cdc86683f5037e05b42829694ad575a54a0d8a19057a517ab54c33707e947ae0e391ea905f0bfc1f8451d8a3a20bc2ab4eff8c763bfc31f482f905e15e21bbc99906ed5a9e3398a7ead47374c7b2567b8fc210844535333802a4cca8a8c50510024542aa5d13b087e1232aa0c01701d940861de8229053907de72e81f69be314fc55196149a732eb43508bb08a83026404a86ee83ef07dcaa5453f866615020fbc1b12cf607dca8643218cd2542494696a283ef37c429f8d3910fa30244308a2f146a28b46e98c8b1a3e3d94b4895af03ee59dc51d901f1f2620bc0b9969483ef07dc43e8d3910c228b468f966d0a7e30245178dd31eca28d464596912b5e28dc4fc842b11661fa41909021147631649e2843f2a81408639382bf19660cdc81087ab0a5601a43d992230e5e1b1c102809b2a210c865fb86451fba1b9c3e68321056e47bc2bd8a3b10a21194a2f56918b4614b4b48816d0cea19020fbc53f1a72) (q (ReplayFast.packedGroup 6 0x236c829567b91ca59ea846c8d92119547638e9724aa2b19ccb3f550d87525472a10c5732a294c76196931ca82b173ca0a4a9d91ce2a729d1c8a92a1922ee45d94209da30cac7685315836a4e8a2f9c5f32629418e24d9062a1d70b8c8755637910a5c1460a559b98962464614824911e552fe74986e70dde1a8c0e94517a592009a124c7ef04921d5a24bc935092e177c34f85169e1b1f1c78643fd9dd20ff291ac7190f9e1d1cbbd8748a3371c643e796370e91426642b85af196d351e5ec8b3f29be466a550caa11715336e5e78c1118062f7c6058bf91ed62ef250ac8551402165a1fec3fd19b628541da8d4707fa0f2c1e085a900461c64acd974d10ba32dc59381f504612bde45e88c12ae2202cb684a1587fa351c011887511d62bdc50a85a92c7e566cba68dd1297d3b7e333822d1bd30a9c151831904d92bde50a83fd1a8e008c43c860d0b521c64b1f97772b3621746dd949915a528561fe8d47004635a42d487192b36217465b81f515ee285419d4af78b5202e405a8d9b2469275657582a48c3723b46b643fd80460ff41e08d690c3654d2333c2272131186e01183fd078235a486d43fd80460ff468088d52a6a008c1fe8d0111aa436a1fecd47004618844ea86dd2342186c5d38a9b16422f345ee8b7917222d0c1cb80fd2e7a305cad4919f15ee26441fd83fd1a4e3a4caf0853b0ccd186e01191a10c362efc5cc8b8316d62cd41ff80cd072e0d144c18c3f2f0223b44ad8c9f08563b7a30dd0db00464684476895b0c3622f4215844b102637a400980112e160054989935b14862bde066839715ed2756bba90db0046235446088bd10ea112c2268393079a204cb8580151bd2004c00893132b06275452157898c2a5e127a2c6151e895e1e38c87c70e8e1d24a9b9298af0b0f3c43d57838f662092bc0c88517bd5dfe37787ef13795df61138cb6ac8f1f4cb23577baa6e5dbeaf9976eaef31c6c3a357778e32566cab75775ae7a54d28d0c8ed0c2a468288bc3af10e90d2639583489fa30c9415282a703e23f4411b849105c2445abb9c325054a0a9c0f8826d060a0c0c4298709091d351eabb973d2aee5ce46a3977307820f2c649c88119255dceabb88d52ee55b462d496d1232d351e6a39576aee7008c43a577197ee21f45fc572f85be01ba83bc3290b6216bc530972f20ed03b6056819101d95dbe05887aeaedb15542a68854aed74cdc5fb5769a9ca56ba7b5c4e30b163daa79ecf3d10ed5d9e170889eaecb045ca0b5763a0761f8c845576196f62ef49b38b60ae7712f47e54023ae763ba4011575f977a2f3c9a08bf8aebb5954b33575bacde3022bacc21f20ed5d5e1ca83a116595cee01195772e7a5cecabb4a15942a221438c959b10ba0ccc19a89a8942b1c64acd8a14aeab23b430a81e7079a3e8c0459440aea721f460157519dc6299aba7c01113c15d362d4863d0c7609d4a9d418b95362c846078c0117762f74aef818aae970c0c13655df981e1fac60b55678116577a8f3c5550fcd1cee11791e68dab1c7436a47378e761cdcab3532f86520224223826b265d5d262d186690c1e1742ba3c4e3048e0ddab9dc02311025ceaa8fc0132a3d52fe38c85a9163e52fcab7885d0c1a5264ba2cdbb0c010176196805cae870f0485c5741abf22b1a0c5c4bd14ce331c50587b90f6e062ab9fc06b00da149433592171dfd24e65fb8bdd181e2c845708a9b177612f4271858b07ae58d47b5869f0d4626ec4dc8dd3199233143968a67059a24e2b9ec8d5118222f44099140adeb0044b7a573b91aa230445e844b089a204c78b573991aa3932a95c205017e54aab9bd5eb18154c9e07383c70c264c9ab9ac88517295cce7a98a0a86ef3acc07e839b06ee278a8c3c615230d58b64748789009e0f340f3861502aa1c4ca2081c32c5923d625e88f4ae63079c30a81552882070c2454e09897a0d8c1b080bf040a3822b97c1f1007d2c7e2d48b1f0bf523d6022842f073623d20c5cd27031616e2b96c0190235062e0c585bc99b718242d48cdb163f17e413a8b1ead670b6416f848ca093168c33990488fc71f8cb594dc39b86230a0c5c18b0ccd5c361ca8b76963f18ec58f8642ab0303f4aa1c39b06e9008eb8681b12a86008cac0572b8896231ab94c44d118d18b662e862d0fae5702aebc9e92bae18f2b63c0cf2d8d5c9e225844d1f855c963f282250e995c8e62e8895045e1d32ab0c22d2ac15c8633996e4ae3f16ec5cb41778116006429381770c855c76939863d05be064c0374023804606c4aa1970cae2f2e045b18e9316595c164679038addb14943d4565f8a76597ab4bc2292c2157162ba85710956021aabec8db1c99370e33497068c37236c9bb402390821e44b8680230e3257d40d8970f28ba27a4ae284f91b86186c6048bbb17ba21842718a35191655f43f488150eb62bcc11d921710b616c451d822104061e643a65217a8ba056c31d461b8362008cb8687192bea5c3ca2e89e92b8a186c2d89217102a5ba404182210e9a41643cb81670c7d485e0d880232e1a57d4b87945d13d25714abe461b8362008cb8695f52e1e517442092172b8a18ec292859900de236c30d4dc3a8ba27a42d495090c02370c0ad885d016a00f430583330235571640988db1179485eafa92170f213e262ba8f88ab3727a4a03cb272c8d2cf61698c488047) (ReplayFast.packedGroup 6 0x55fc22195a1028a45aa87fc0490782217cb1b832b08120d8c73b822f044e55b4204832b149e598c037868d088210fc0cf94c3117314aca8c8640809301243c187191e1a1f1cbc388eb0f060c948d98854809355b442f963700922354221967f117248bc9b488c12a1e2bcc00a801126661a5400e958327850126ab690952ada012474ed44b1815293e87f8a4e95af05b482c4a4f8e321f4429295872a3258ca024c04910be58dc874871910fa2e4c5278b61048e2b5c38c8e9d057e43fc89d966307ea05b482c958ea1ff1f44aad4e9d90fa2dec8748b9316c20e54ab68f612b0e44ecb31842b06e226546458dfa949f217cb1b887d0e32293c56bc85b066e0ce450c852d21fe41640b686430d2a5372527c7870e32217cb1b8a4f057e088456b8a7b20b244ec74e4a4f90be58dc43e956d1ec2561c89d9663088210fca0d852b29ba1a5431d864302da1a4a024d56d17ee217cb1b90e91722577c6078ae11642539460b8a9b16f21c640248b5f149e216c19b8339147614b487f905902da19043228f37177543fe29690ff1f5d01261ca8247219e1d5c7f48fe701fa04045058a111426322c2738d2713f2243c5289297261a40744928049061e2462527d56d29ca305c42f96370f0e5e5482c87d1081a598c21588b3149e2774bb457958e321d24110822b1ec2561c89d806f2cc64f8c0b6844115e614ac9c58642a1d31c6421e8331076a519c9498da7071200f48749675081a4162aabd50f2f264e32a90c4c92aae5992a5ec8d120d93bde1958727057e5e54a5e87ff002605cc1fa95211f41047e7948bbc821305d42d8832b0116042408f835d28be228c77b411f82ea16c405e811f0ec1042606c810901795e5640082bd2979543eb3f80132a1e5e52bd8cc7b00dd32963f391e719493bde0ba85b1065648849f4864307ba149477b55318d9654c2bd7c069045e32e2bd6d4491431561e38c87d10a4a57ccb198fa72b0e146c32181752c7152ee3e894baaf571d340b18748af5359fc9b497952719480631883f291731c64b3f93ff08ae028436488132e2a14ac45e87b11966480445c53ffacfe4da4bca80a09d03024400a8b1726b64ffc74057a78f62546445c57a586620e22489c4e50ea90126489891900920844140511189c64442bd1c4ad0a1d5e8625696d58f064a72917c6cb08ae230281dc8c90fc740ec3f191368aff15fc46895712daa48bcb9e579f83a21baab61cdd31a4e5c6ab5dc8c92d865aec44e579daf1a59fcbcdcaf32f33115cbca5797af1a5d3eba797952dea59feb3f833902ea47d2bcac1731f265e4aba7c4552a1e115c00a974eaf27022436595312f2314b426a567f902a0af4b3f87252f1f14b43d8578d8d924da4295881319665464a8d8643164e479c1f587acadab1154b6a5703964e479a84dc8dd2e06426aa33c72528cd5c9eb638342ad0314acb4096faae0321f45c8512f87fa3ba489756ff8c2a5102b0fd61f174957ee46c95fb2ae23f04b9396feabf72364b8088c0a53b1c6494e50c597262d845a295fb048e0e6c07e90c4a9bb5374608578b910254d2bc0c32d01095dee19a811cae4b1ecc426563799ba58dab0fd7052b713376b928cdd0d6a587cbbbcba91dd24e8ab0fcee92e4a3374897c6b524493f461e58fd10de1443647583cb064a283436c81c7221939964298e6510993376b928cdd174244bc4428c0aa25f1b2436580a111aa3c6a66ed7252eee44bcb0f86952ef63ba45d1962519b95deebbb8ee924495dde46a86cb0d925ddc78d8f16aeef1b2436588d50d2a5ddc78d938caeef3ba446a8881228222fc3f497771fcd587e72e961f174e436c36486cb2eca3c5ab0fce5d244a397436486cb2eca587abbbc4e317755dd67588bdcaecb112cbb2573d80220054b9e576591a25bfabb1c011002a004c4fd573d8026290aa5fc01900360cea130c01306665404130885c935723cc4a989ab297e14d42c58026ae4b0ff4b1bcba5110258dc609571ba2c25c6462591d525295c663dc94c7842e1cbaa44cb17298d413e46f904ea0ef16a483b541f802e5c6239bc7390e6d018e22c80629137226c73d4f9d883a3e72915c3c3291147ce875922a9db30cd476c44138826507a735d1f31cd55b6640696d90e3e3c446f688bd0d9e5c6a471c8e3293e401c8e45723901a234c45e86b50e3e1afc45f81c72e37026c3ba809d05fe1ec475d8549125953161b9810101fe531250ec397143947c695991f0abc70054af14fd191de3f42b84c5a32e111d860ba876098db1c6463656db91125b6a14dc0690535531e04894c6927f0e8449f504f8c1e413ab8cc3352ec91cde38b8736ad7329ccb8d562dac5a46829c3d0eb2d714ae62b892b8a41b10fc90640639032018a47fc72311fd4a8658b93869137226c9504aab8d9a2aaa7cec0691f394e8600a93a0adcf1c64b8c56d7ae465d8a983c447260d4b0e21f92c2ac97592c8ac5545838e5512ac5c7252b15544619b9510a927006ca49543da87a0542a44c5a129113dd600d8f749eef1b147bb503584ce40d28d5ce6b23555ac630896b0ada3236cb6b515180d24542b3fc8152dcd408618f9020ab4b569462c4ae790ae2b9ab05c16d2c15532ea6589e8a9d30cb4a74522b85c648aa776c7231dd9529e1d894a69daf1c7476b4f638b463d8aa0fc329283d3a862388ea0a0a7))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x542630c06d0a92318256bc049028a2b5c7a886210dba42540c5866b28ba44ecb5e90e9088210fca618cd710ae1c9c91c4cd7a12a563466b96e0a1d35174b5e90cd2ba648e27a8c62100921b740a28ad7212a062c62c89e91ea21c9c8748441087e530c295963919ae32ca874cc5913d23d4415f8727066e188402486dd212a062cb3a8ffd19af1ecc3f4887d19ad2b5e02493d915ae14ac52790e911da327c027975522d2216cb30842b088210fc9c6935b2ec602847cb974726252b5e4f48c590e3258e456b863ea7b3293c38c866f28ba416415b958d27b15336a2e9220a70f1ed474152399ea21c9429689e90cd6135c56d8ab72b8a13f266bcc0b17be2ef466b8c02a2d327a462c871929f618f4910902f125e0fb43e99168a0771d2c17087468317062c6044af7941e05cc9f48f930105283e044808b2f21051646f8a0e809301240a286c52076234457b52298886230281dc049028a1b141fe903b2d765e3402481450d8a0ff4b5d92290b5259fc8cb522981165e6281dc049028a1b141fe85a9207640bcb3f92292f26465a914c5a9125e4da41f48d9aa08f022cbc949d591d60f2c37883250f121834732804d13a923d6b9e8f172ec64d6ca0d8f972626028447a96f4828b3ba40a295769caf21f45bd457f863a11142bf4a8baec64cccb9e8f972626498437296f493cf01ac03487e6907b0c143d844a995162b445888926894b010401e8600828b3ba40a29797009216a472b84a511d620f4254904713cd41d6a66860d1455279e9418dd7148627244fd89e113ca28f44f38a2b048e0e6c25e80451cee081450350478d8e1b0cb3b843f002128ae52189c913f6278451589e70dca27ba41ec0490b52411c941883ca08f16a4bce483d809220f429287cb2ea65a0c02044a59dd2395c02485a9212a129436186c725065c92252ce571dd201242d492830949395e7749797009216a4497902f208e293c19c883d1cae10fc9c34e5780925e5c77485a9205e411c527892f067220f43639075079a36ec38c8145247257d443885fd223a09d4a9e95b31d3a0af472b507580925e5c77485a9205e411c527892f067220f436386c324520124bcb8ee90b5240bc8238a4f125e0ce441e86c70d8644ec38c8145247241d415e808507e614b43158e9ca0eb206c00a9075299a21ac24452398d8616a4497832b0e3240bc8db93872a6e0af4b198e9d1caf42c482c483d809216a491c974c828b01240a28e570812399ca7489d9107a129272bc83d1cad5ea65bc8b9116865d7e1cb8f58907b01244ec86c70d86051414485a9250620f4b92d771298610fc15e96771ea21c942968c490f621ecc3f4972510fa3044baf8c02ae4b30046079341177520f602485a925060f2c0a29797220a1e1c41e860d149e013489d8de9045601bc0b69387087e0af41f953878d8e1b0ca614e5780920514bcb83cb2e9a2c9c2d492831cae4e1c02684a50f125c92252c0490b522c3cbcb974d2e0612947a8979dacee05d4220843f1b36465a252c4a52b654e1e02485a925060514bcb8c9f125e23ac19c974d149e48e6349816d0c8648e4296803c9caf01242d49283028a0f2cbcb860d23ee44142fd8b0f021a00f4ba684a52e0656ca0a2c3cb11c2395c207807d1bae31749c3831f02895e5e21e8331076a0124bd28aa30b5240140fe94671ded226e470889b00f93e9e08983bb1f4e46c28fbc7892b0d20be41783f489531c94296953d100247da252c4a9094a5d4abcac10d0bf95da608c8b16aea716a4a9d8642a5070cdc9415725846e37a2b55c0cd02694f0e2d485f90bf609d49e150478b521c64b6a87c72a6e486c82386430c8254f46e855a19c1e1d1a41ed0ad0f12561c02685a90e325b543e3892f2a6e486c19b87a904da20f4152558f878e365aac3c3cf1b2d54863c383c51dbd539e66a809b1b3953761dc90aca89719e462e8d93131d4f0e0538642a45f0b7c11c520185c6329271ec1131c7945ae2a984d6a1ff0b7c9f14fa781360e3277bc03d007e0e3274ec7191f4e2b5c320421da4025642024c85f2c6e012410e84432d765ea22bfc48f091206640f4421d80922f7c774821c828b12442208dac8093217cb1b8049028a15fc1958e7708123a7422194bd01a60fba74ec1451cba42542bf885f2c6e051402483c10656102473b8e5d1dee3a744ec82330f9a21f4b644e9d980228767048bba8aff051472e88eb0092217cb1b8e9d088615fcbb29571118248bc0508af30d2a5bd450e93329d3b051472e8e9d028a397484a885f2c6e30bc0a290ff0092397442f963707a645ac32b89d92ea64f0c3509760a787195c794887d1779276647589d8a2d723ac60094e517765da425e89db29ce3fa46e983250f121fa4b92872ca1ff217cb1b8331087a59843e5955b076a0e2cbd288eb283233bca33826b010a042c30c49399272300266dd28b11350516024885f2c6e3ba40a288d508862304bc6967f2f3a48bcbcb93ff0d2a4cccb9e8a1d8cae3ca4bb1414580923ba4bb89095028a195c43e8cda828b012484a977118123004a728c0f07ae2eea084cf2113b6376450e404990be58dcab680491cee10241e081450f0649344758d69258608bc1138f0d2daa1f1ca9090ff10fa286408496aaa1ff28ec0848af2828b01241e0885f2c6e0cac20483631cee08bc73390ff11aa) (ReplayFast.packedGroup 6 0x50ee6df8012a7a70ff40a28ee920be48043bc8e1329863ba43bc8e130f023a948028268a40344d458386d909e617acacb505f87fa324477486b10d661d843c087791c26013c0488b17225e33f474e47618d664884583905f0d661d828a5c301031544d62b985770ed943a62a991348573004c15c83f7060e13dc484509b8a5a4a1cb8187a902c61d8c55b4e13867e204415e87b10c6e14b4900829a9c230f649434cdd8db24e64583476187d6204415e87b1031614b402043eb8d6e4db400893bc86030bf4180876e828b0ff438f83fd07d605146df852b101e5c54a8c945d0c7505161f583fd028a1df43fd8e4709ae533487485a909ed135e15b87cd0f5505161fe84d7002e006c66b85a909ee051400988112bf905161fe83eb09ae0514220876099af0cdca69476195ee417a26bc3eb028a3d841fe8cdd0ef21e041f5814509ae533464880690ec238440788d4310224f9466b912e9c233164b5e801121d60cfa6a1cadf0a5a2b6a66ec3eb028a0ff493584d7299a337491093e91c224ef43e9852d002a204456d4cdd87fa49ac3b0ca0f1a86020a1f5c3fd0e3e384c1f583fd0efa33746df87609c270fac66e83fd0efa384ca8c96809c270ff43b0c44124410fae1fe871f07d60ff43b08dbf8a56203c659476199ba0faca8c909b10ba384c04343eb87fa1c7c66e83eb0882452a1f5ccdd07fa11049108ee907d616bc2d885a90106517a1f5c3fd0ef23ba466e876102e605d41f58dbf13d25c0c624476187fa1de47748cdd0c8618f42a3852d2e061a4c75d819f0ec2020c6dfc4a51b7d49ae2d785b127794886583809b195a1dba862c82f0ec1426e2d88d4299bb431484d93e907fa1df438f8cdd100a1db4278922099bb0ff43be926b066e1fec66e526ba1360ff43be926aa77b00fc0208772a4d74fa457b8e110ff6141404e8adf02da53646a750c587fa51249f494b1218a16a4935808b09ea17e4300860d28fe046a935c3fd289252c4862926b0b524fa41fe943b2e0618ec4f48797203e1292935c5a928924fa49e995130c7943161fe944927d252c493590c52a764ef2618c4f1186154ee407901f233213c456f50c5a4d60ff4a2493e915ee544cb8190c4aa2751243bc8e110fa24164b30816d2162216c3cf8642a893226c4708d8ea4d70ff4a58926b289152c638f83fca6174c2cb8b5449a892510462c8af728bf16bc6df83fca89318f40b9944118b20ff44f48dbea883238403e543ba7d216a457b833f27b3005400984a4a7a721748028337289e54ea9decb33043a5c0a994cbcf177a2dec5b08b450056300a935cc59101e27a4910d01f010d38469f48af7067e005400980411c21431619f80151b7d417e80f881100253846a1d95fc9b7f13dcafe8811298533763b7826303f24ef47f24ca19942087633b913718ba19e461d82b704393286650885b29921f5429295a31149328642e965719421f5c4524b078ee62bac3b647098ae215b43b6451d8ede15d43b943fd8092019435a8ead07f9135e036866b2441019602480650d621824236c8ed1bae4be49e1429b905e517c19b808483170ce4708406590be3374024818b11d201941958e7708120f041b1829b087a13fc236804d01da0fd406987891b7d11b68d0926b0f12013a14dc409186e122c0f380ec80cb062c02488e909ae110421e843f00ca3f440279449225e4f642c987ff053614742364065809223a43c190c5009a36fc38485930d6611b482f8a010fba383ca2e81e500c91c26290973c88db164c3598853064611b4a2e87108a434c4c9c69763014249849ad8f9701fa03341cb8045048e4fd226bc18b0a4220040c5852127a6012404684fd09ae0c74474909710a6552c38488728a43062c02490a511d214849e98fd1009e2c1ca2493d915ee4ca282fc8e906465174388847f10e914860c58049214a23a49e98fd128822c1c82f451d8b2623a4a89816328ba148438884fb03ca14740375449ac5a1adc74e505f9fa2013c82f913b2cc249ac42c885b27b25a0457b912e960f0cc41da91871b4e0e240338b06a88301249e98fd1214a23a48d093d915ee44bc2c9829b10954f6635986b7225d3f4647487891fa25e2402653d3809249343c191a1009a5e1c6dfc8e907965dcc37844d7857a417c26b8dbf2dc605d49e944d78f96141426b816d29624f4e80f8ab701094ca63ff912e85370a6c28252c3979a30045dd8b7916be00ac5a1512fa6263e5cb7a97632e7a00ac93050e9a8ba148284ac01b236d2b5e3e387192435062e024818b225e5dda527c87d174d062e0248ad70d661adc476818b0dea19ac336945d29860c5e18b954a8317012456b88ed0d2a1b74310807d149e42540c5887d21d143168d083cd03ce1854a208787009d3a761e681e72dfd293e02488ed149e44ec74e832b1cee0f0473392c3045e4ca41b1806f032e124274eca4f2276012456b86b30d6e1be44768695193e3a740278c0b17be49ac8624e9d809223b403e8a4f22761c6456b86b30d6e1be464f804f24d63a74319852d10ba40bc19c93d29d3b293c89d87190d66512474e963301de18d482c81e5034549ae47683cd2e611be647692f9087a0ed437c848f2f4a0bdcb1552398e320adc82c87aea2d31854486878d10e543a66058bdf177a30446018e8f24d628fa7a8c04d054d335e1e681e70c2a)) (q (ReplayFast.packedGroup 6 0x144437681a7025226f261ec6b50d961b2436286952cfe110c84d933300225d8c009938d24c23a04018952f003a138c844886701fa162c0808a2d146e30f44fc87ed0fde4a3c954547f98321b2c36480a12cfe517e657975aa8770eb41c54cbd863e32f299ec44325af236446052a1809e05328e0c71d044a1d2288dc8cf209141be0738368a063202c46c831d1cc93b0e1e18fb0995f233c8184c19983232bc362906f1d86438c38f85a3187218f4b8381bf27d64882837cc190d8a438c65794cb0b4641ba657c80d0e3e1b1437d969118664a8263ecc0116f2291c5af4c1998fa306476191c11832438ca65880d0e3e168c61c970709ee4fac3b64c198b46319c406871f23821b243658acf195e306427b95fd27d602bc9ca4c7da382168c63e90e3299641bead390e32e0e3b0e40690e30e3e3f74b8a8ec31a87113404e4c7d901a1c7c96b918b0d921b2c63e871f101a2b3c96b91c108d2168c83784f7267a00642968d430c8201ac88d506fa0de2c1a99ec4f709324cf4a8a54218e421c8c04153eb8e7e058a761c44b1d854d8e4669048a31723649b14caf8d921b2c63e8717195e132c8c553d397ee4dee7ae8bbaa67b168ca108499094256f49cd52d78d921b2c04e4c318e4230c400a52c3866e1202817c717099640bc961885c87d71c841f552c386724ef2654c1db195132be35a86cb0d9211a438b903b0e96462c58397090462426c657920184ba460a8e0c5a318ce203438f92832cfe0ce483a8adf21365e428c5c6c90d96398a8a5c4a1217d4436468918a9957200c65550ef8666534a033c067072143a6198893088b3116446350a38b46470284dc6c90d96005283ac5a30d92204c29596910c861c94b5a5047a08e59fc2d189ef24c21c9436488132d213fce00880150075366675f82152e6527beb3f953113de49840ba8d988677006400d833b21a50c5615883150611307606d85d493db184c2d1942901ce0f1c4f68613078e30740b188789fbf4a343d68deba51a090c3d849fb8c2624324f2c24302c511a646a8fdf08d24d8c4ad8985802a004404880131309256e3648dea8a4f374c2c592d688d323547f984691fbe235478d801088d3149c46a90570e4e1c9451d89e508d222fc2218881135111a683a90a30e4a1c9c38c89e111aa415c51d87b5010e3c6c23487e913f511a6334860f0d6a256c23493a493f73f7c02094ef271a4ccc75789fa8a4f23547ef85271e36004c7f9c6c91b45149e2d1885d1fbe235429380b91e3600446ccc6c91b31149e7ef85a31fe61b2404385271d5a31a27f9c5a310ba41d47ef804b11aa3fcc82b8f1b002a02845799017003a293484d8091007627241e58c9f274a4e8499997630b1628243f488bf08860cec89490210a4a4a34b354a099412299a84dd35b00964c4c00a9017149a33dcbb14ff39fbe2354b9c8449076a1b1445f90d11fe541d67ef804b11aa55c4bb289d900263e5c58b801500225d8c989804129de293440b80a120be33dc51e505f88920ed47824cf789c6091c1cd80fd19ee3afa40bc77d102d3f7e46a86cb26ed39de408937a9ce3203cb704e6389ee2c1a709ccb7236e08c403684ce95df097c1dc8aee9c23237c4394dc58e1212845834d1587fa43a40b14cdda67a2b1a587c8110f6105de321863b032a05da15cc3fd028a0ae4365845721c5205e4018fe4857305141fe82b90d8a1b2463e8817161d31f600d801309ee20644844b0f828a0ae41fe86c92cfe00544eac091130b010437e4817acfe00423b0c0150c6b1c7c9de42b9828a0ff437d87610c6a50ec1fe87790e3e0ae43b083fd028a1bec40b880d0139205e0a283fd102e54640438c311cc22c3a3b0c3fd028a1bec2d881752ae91bee22a8ec28c6b18d40098dbf07f918d60a283fd0e3e4ef41f592211d8600521f5c81709e21db215cc1452e460ff20a2c3fd0e3e0512145c8eb1a0105160a283fd05161df415c8173038e0fac7c9926a87d7051415c86b707fa0a2c3be86c7221a071c0b98089200a1fec7c993ea85730ff40a2828b0efa44d447582b90db218d42d483ea8c6b39c400943eb87fa0a2c3be88eb028a44d458382b90db217ac47e89d509e648846738cdd229641d215cd1350572004c1f542b9900e0c7473190970df6552a145c145057205cc0e38f932b12051415c81c702e63e4c1fe94490d8e1adc145877910ba0ce484d90ee8517051415c9005038e05cc7c98c370376071436386b707fa18d4497833921de14b4943828b09321d2c3a391b720b243ac1e590b1090e1e644c2428ba8921dcc7ba84ab07961324882913b0d261864243819f0516053231ac14505721b1c1fe81c7289205cc61b81bb038a1adc045869518fa136427b84a1250e19143b0863498fb051415c86b7200a071c0b98f9307fa51240e280890d2a1db43b98269051231f40418339031602f43d280bf250e19146e2887d17f2304468a8bbc9b8b303c5dd8bf71a2b34542dd4c7d8a5a38442554635809e18d443e8bcd17ba4b0c63e83cd1fbd1d86144863510fa303c6008bbb17ee2c6c37ccdc51ea918d65ef8bf918223cd45de42b9828a0ff470985af0b6216a415c90ef1b7e1b6215cc6350b5216c42d7885b07fa1acc47687610df20ae46c7877929b200ec74e912f1cee102406983f49c273ba40a283fd20be48043bc8e1327a6) (ReplayFast.packedGroup 6 0x2f6c62384e316ee161c3f487971d5e299c3da8a0b1422304c6ec89c12736229428480bf07f20d222c3cc3d0b46167c31e44fb8ce656e2208cc1908d2045418d8ba5187a008c65795b88637045461e8469244659fc649947f02ef5e647e14115987a04540bb87fd2d9d05de61e81150cd227a46a68c190b4605dc18d8411004613ec33484110b4630f431d852513d230e46a696e50e1a20542c3470d8b4619a461c8c3d0c7614942cc859791b655522c3c71929e641643a2816b2f023dca208c5a3187a18ec29292232cca1f4c636431b82ee30f408a866913d2353460c85a30636008c20884fba42e05c43e991c10105104660c8c3d0636008c0bb87190b460454334863b18724d8c6a694ff25de184420888150f2e2bcc78b926126261d2474c83a5040a34ec5174411822a168c61e86690c760c6c6a6817726c630e4292859913d21044b7487190b320c82208c71915e60c86a7996d120b10c6e61e811502ee1c6433485a31872353460c92232cfe05cc74082b70fa62c5c050976324c20e643d58d6110c61fa468c938c82ef168c08a8669187a27a46a6817702e2020c8798c3d022a168c3348c390c7614942cc8d4d02ee06d4386861113d2569c76041778b4630f408a86690c7614940bb96df2aa105de61e81150b4619a427d846918321e2c08a8321187a19a44f485a318724d8c1e992232cfe05dcad2950f13de5d3c74082b701220284bb18ff3271a4e844cd898100620074430839912d23bbc5178a35145a3e5c1028dd3191630fc15095e314ce0b6c16e84b10fd21fb46b2842b2989045661e8c1908d204543fe884108220c6c2cb85870e321f1c786929d2f5e246c3a487ab2b325654a7980b08b2f168c04587a10cea3f74338850523de165c42782d105b60b646248f7901050c6e08a87fd187a0c6c46347a193d218ec31e852502ce1414ada431b822a1ff460c84691082104418d844d0b0d167e0df88c686371c643e38f0d23661d243d5884f01620c6c5574587822a5bf408a8411183211a44208c3d0ffa554433a86710a0a165c46c884a89f727a4ad396e4882330f499e4177987a488cb3f8c9328fe5e6a08acc3d183240c42cf8411004613ec5658861146a322c0bb85870f421fa4a588861011628d480681148f43113485e4587987a30642d18b1f232e2bec61c8d9b26d219d42e5902d08ca11ac1b14177987a306401185a321e6161c58f8607009a05dc04591ed0f423f745c8826d2282408485e8b5f0fd23d5a0bbcc3d1832008c2d190f30b0e2c7c0bb8af2959730f460c80230b4643cc2c3975a82ef2bec61c8d9b102614ac0bb9369010e19d433885c90b9640b4b73846b2a9e2b2a2c3c5a30ce6575c65744fb8b3e11a461e84111832008c81884fb0b0e5ba43d081a51eee52c42d18e950e32411c25697090e95411eaed8861146a38cc4408b9d20162e623d0cc3d0b465c44194928521a655bc04187a102e2190a74ac861146a38ccb7b95db1102218451a8c8b1c6640345178dd3067a2e7455c8b9925522c8c5cf8b7d09c61a7c76d96cd0e5e1d647fa82c512c63a527bbcc19082259bc2c34ea78e3240ea2c3c469187a167c2088c1900463a9c27d90310b4630245798a9b16422b845fb8bbb17ba303c0d2858b09c6218451a8a371c66322ca2f89f92c6a14443f487ed0fde12b4b888ff5124a311c5c889170c8a3f74b7386ef058630042c38ebf123207440234ea78b4619cc8cd89e92b4e311a208c59f187a488c208806d0656110cb314c93902614ac65990748b3f40c461e8c190b46411c011911b0b3e2c7c3038c930fd2204c8cb975b10c228bc51a8dd9201a322c7538f77296147b64f4863d09f206f45694f7790261fa460c8c3d0046045644081149d83168c8f64115973a2e8c2c588250f6604545914ea7834a2de454d8b2115c22fdc5dd8c0f174e2d0c2c583a51d4e20943d98e151802045638c87470e92140470d84cb03ea04540414e158b160b249dd8da123ba1d54174891909c22492649c59f1832411c61e8b1f0c0e013488d80232062168cb8890bd117a1134237846b232e218461c8d9b0a5628d433a85c91d823ddc7199713002e136413682a5192651322cfd0472236167c3f48e1510c228d4a2f94b110c228d464588812995533e5338bd2a9971fa4b18545f99162eec5338bdc9c2b3064823945e8b3f411c27d911b187a40c4b94962089f730f460c85a3187214ac0bb867109f6167c70a511b987a446a823d031187a30642d1922328fe110c2058af727d2433483a90470142005474097630732412c8cb8a4d10ca1fa468c547f8ce61f5ca675031987a3dfe40a972a995f168c339972113d2569c266971d243d30f62348c3d1f8259fc5d2916f2b7130f623486c50d6a306436586c90d2a30f442090312ec602847bf938c987b1b1436586c90d2a51fc4308a2d1a3e30f4bb18e8f271930f636286b528fe1a54173967f195e4224a5886950d8a1ad4234947f05ce59fc6579089187a218451a8e330b462204954cb9d17322e8c271858b1eba142432284ad188d30f6a3f86cb0d9230f4657962105ce1b1435a947f187a32bc34a9089255252c64408b94a5531a5436286b528fe30f465782e7211222044308a2d1a3e3a3c5cc508990c228dc4fc8a35191638cc5708bf717762f746078a6709c64224947858b0fda))) (q (q (ReplayFast.packedGroup 6 0x2ec4918719144e0454b068af322824b5c05d80232eb62fdc4308a2d1a3e341461f8a3519162e4454d8b210e321ca446387e91226145c93194c516be0e6436f8b7910b64d0cb23956e8a2f303c4308a351916244c5fb8a2d1a3e34148068b91174e2b8454d8b21085a299c28b8d3a944f438c4068d4292735c140bb8115124602ec513809d08924b5c4308a2f2eb6583469386cb110224e2365c6cb1739289eb8281771246289c22696e92281289e0bb97052eea289c08a9705017605dc96b8861145e349c526976b0d96220408a81772e0a21845178d272eb65dac3658a2d1a3e34146bb8a35191640346e98a39146e31b405d86211642303c5c88c010d92458463d8d3b120a30a44e3849724a6139487080c5a1ae03143dc967d0e5d31ee3f78eb68d972e9cb1285bb173e21845178d851ba657745d181890d95293608a960c944f248c05d90e3101a1c7c6a14a0f83f209a204ed0e3101a1c7c22d809c8f4727a47ea8ab68317091c13f4177924602ec08a8a4d031605dc409852b19665464a8d8643164e05b40ba806f18f6289a0c5c7a31f86283c22b818b1d85293649180bb022a3dcc7408ca12aae204c2958cb32a32546c3218b2702da05d40378a4d18f71c9463d4e8186d6114c9b48af71d013fce409904a9943110c650469398f61a4a650cf7301764fa457b811512463fcc9ff9369118e5cf4579935b002a004c99987e90ffa2604018801d2b06266c4309003145e28d42568d27201a322c2dd92c91226435c05f8ca10e521c644d58ed124c2598420483630fa251c24d5c3991355328608a973d10c228bc6c28af307a65d3c9d094a92cda4fb444947a3902640c445e418b82e63e4c65080830f46062a7b9c0bb1ee540c62958cb32a32546cb2b8895056e1eb27f9d0e3101a1c7c22b88bd013a14ac6df97152f4d3f060f8826c9eff2e341cc8b749b87247448c88fb1b8603fc98d4f79a4aa0d1c1fd9372935721945178d27252e28dc4fc9209135616e27bbc723158d3dce46792289a0b139c6824ec388ae231a75bc24d0ead3a5e1948e969d37097c8c14e97821e50ea74ac039006a178c5624dc3924a23cc07f8a889a0b1a7c2ef4c6d807200d45e9d2531589275625e8e38936312e4493492381763dfa420c7171d6d1b7e1ce8399073e2d7c5bc8ec316851b2eb298db92cda0b2c44096b88d931a8c8fe44978d46177407f8759185a12dc24b45178d46241461489b10a2e400c36f82c923a91b1640a8458860716c438f87ab1f362254b1d41038e2e211205dc1150d921b2c05d909b01220044009804102061bf41fe420d8ef21c5c583410190c23d745178a35145a28dc8018d271916347c4fc92db069216ec2f085df1e42493c375810109ce060c4de820d04920022081c0bb0d921b2c7e0810301421b149c6869510c228b468f8e8f2ec5083607f84e709ca04046168861146a322c5178d2722c208343f78756820702ec36486cb0026426c00889d4817702ec08a83fd0206248a092c71f0f0239da081c11507fa1c7c40a86c90d8a0c0c17f86fd1a0a1ec205dd67f0d8a5c14bba884106d6370cb3f86c5022a02ecb1b82e70d2a2f4c63688610cae28bc5168a371a4e347c4fc88810b76177c2f092d12c0a1bac5d0924f09ce069c092810298db1a5408a86c52e0a02ecb3f9637108220549c082e71a752f4eb82967f1d292106b3f86c52e0a5dd46e1967f0d8a045405d96372e0a112c40a82e70d2a2f4c74b88d9063a210484b884d10a6324c2bd839310ca28b451b8d1f13f2177c2f092d10dce195c6364e9785ce34ec32b888115722e845be8861145e28b451b8d271a3e27e42dd85df0bc23c8437584e7020251ea69dd08918112f4eb82976a81775c1405d8c132cfe55e205dd18b022a5c14362869501762f4c5ec910f1eba2eb205dc71f102a1a5405d928109b218de6f785de817721846e1871f23160454b8288152cfe0b9c36586c90d2a28bc51a8a2d146e349c6c28dd9201a25cc68f89f91aee177c2f092d109b2242437e95cf29b208ec17e87ab0f621ecc29686372bfa02ec74a88810bc203cc6078b9116be3c840808b431d2e34ec5bc4e97a5a24a5c8d792af23e21bb491b89bc9d2b5a3c5fb40bb9aee2e745d18ba72c4a2df4b018b4b2db61b9c08093cb01764aba6e1c1152e0a59fcb064d4d91022e5a69dc0d92b8534662568ab6995f1f3c90f93eb0e99324e244848f227648c41718199085131b66048bf71722139c37386ed1e42040432c89bc841b139408080ff2b3629743dc820d1de131a60998ae8987b2bc496e8aec983340ccaca4acb8eaa30224f7c08b0a5631a248dc25b1d351e865a18881165d1c36af88e971655167e05784808b2f313c243458784da0a7a27dc22b053d11a65bc8c25172110460e792ae869314ec29a86e686431c8c3b741718e421c8c042411588d20454afd81708637112c40a88c282e330f40b885a306365cfc3348c390b320c840448596864305c461e85a306365cfc3348c390b3211a408a8d4d13d23f0c40a83490e320c821a4c5a302e219a461e89e90636569c46d8dc282e311a408a831b174a306461e80230b4610441a484fb13d218ec31e852502ce05c403790592382289a1a4c469022a0c6c5d284fb183211a408a8c0717fe10440458bb9181a2fd42c58c3d0b4627a431d91ed2b4e) (ReplayFast.packedGroup 6 0x30021bbcb2f17320ddc5a553838efa339a9b9c6191ae54da635d870a9c374c1c70d808b1be54d8e0e285f8a69f1a6c7aa533d8442487a99bd2d71be54c3e89b8c2b07e14b5647092d4a617573403753078c0a168498352d58c0a16846ba887713f61e1c3c083c5077203ac96a9307a61e32ea96ac6050b424b5496bc08b038a386c8fc52d59be6046c2e980190d0a1342075c5a10baa03ac0558019197658a42fe4f81956e3e04b434c1d8c26169c60e52cb913e22843eb9008a5871edca3e52a991421f5c803528180522fb2927c9b91a3e00a2615c339258520862da8613269e394a07cc0f901ea208428884e189ba1384615482190421d5a90bc64d2f3d47f641287550b06162c24a84e8a3df107c45250f5a1ea2f2a8f6cb1317d62fdc3238bcca367227c44e8417200d38868758e20a35f1e0443a519b90fe303a8cbc78115dd460e4418c10a2c754ac2de483d86fe20f288dc1c50da5443e2de8bcea1bf0a94151831f046d43565e590f50b7542f642c885b095542ae06c8da8a0f341e4430509b8b5617f2369c6d300461b62844c2291bd141d62aa868aa09b008c0d8504790c230527f9cff30b7541164308c12a067097418c82a4a06323646aa4ff39626191c5f54fdb811a022418c82a50136121a7c4d231290e01ba7bcc01902413dce2a98f18824f0e940934f498c1e36022b5c56b0aee1c4a50cc5a50b4e2862775ceeb168a2ef407480690b6a0f0427f91471822216c19492d51726132c41c85d7213e19147b386051ca62fe48a980fd1eaa3eec2f04f178782451a775c351009e3b0e07483c70c263f6c0ab4eb7883e238444f4e8191be227c44e8e518d02422a716c10d287d38661e78e7c9b470f2c73e83fc9aef0cac1b190ab01d20b8403741038e2e1de428e81029ab71c643e792351ab615d43b1881b04ea57ca6adc7190f521eac25082752a6e1dec3a681f3155e513c2d694989aa32164aa3498783fe21644c387ab0a921ec26a6c023173507ee0fd885b10b214743b788110f2e4a1c00948b7916a22dc0e44d43a6664e3405089c722e65d8c34b8e8f09c6162c71689de9a77008c3d881ff22523c1c046808922c500f62fc85fd0d9a1b3c05a803d162e20544c34ca19026203427c4c398e3241643a6822f044e3c642a3806e8b9b17340c8927f18765d7259ec6730cfa2e6c34d8b9c963f2cf49d74ad38d922f7a548c1a9034e0dca526c39f10c9289e94b8a9093df010c28946b5979e356c601402380461ad44f78da313de289a51cc22f0e91289e0118a2714723c6c8de96e89473008c35a970522822302513d383004527be46d8022938f0054a8f49ab8ef64d0a4adcb2f07062d9249cc22b1971249e22988c09247206445e47a38e2e526236fc3991e9228bc5168dd31a4e376468f8fed252e458468286c9124d04560ed96ea8177202cb784023822a02ec011904d07f91b2e3c08ef48d270994775886d0711125eab18e18804702ec24b80230d963e24b8285a9022a1b7c6cd8c390e3227bc0b586928dbf02ec01184970d963e2445e88d9217a5c142d481150a5630e459391e71e151b2e24b80bb1fe5145e38b87770ed9125e05d8023124616a40bb97052f32125c28b86df0d951e8625685be8dbf5e642d4811502222b4c8f6940709f1145e01185a92e0a02ec49181772f32125c22692d70a2e1b2e08a861f163d145ebcc85a9022a044456991ed09f22c9c8f393ae892f02ec49180230b5205dc22690e282ef00449ec402382ee008cb0f409d9a4e3764b9385b8804702749b4844900450316295871f09da5c5486f837f0edd008e0bb97052eea02ec0bb9705013a204c49188bd11b24da4237846b0a2e008c215852b022a031424b87192e2a1ec4058837f1e0e0a7c333915910ca5d6c3a58a2f145a12b46938c3f2d1e502c8224497822a05dcb82809d0176145c4099369117a11ac23788d9018a21845178d27092e22043654497822a3532062c0bb0046248c4099369085614ac2ac81150c422f346048b9124c62d7c0628c010e325c543d880b106fe0a7a062cbf7172230246078861145a347c3648c3f146a322c8068a2f1a4e374c51c8a37174e2b8454d8b2122c231ec69d89051852271c24b925306f213943a980c48a2f02ec0bb9705013a14ac409808b022a248c871871f1666256c728842b2e2a1ec46a8846b08ca11c4058837f1e0e5b84037876f0eea460c00b81ff2c96136430b804f024242e44328155145e28d45168d271c6630fca26930b1d6232143d0409d822a5c140bb8923017624e428b809d08924b5c46387e92eea5834011975b0dbe5a3c32b88811e2e21845178d272e3e02fc3d18b2f1d262d94b1f83a920ed1e8e1d9810f03b6185c0a846df97ee2e9c5798c0f10c228bc51a8d271bb2322c3d186df13551e8e96587570eaa2d7c11d84d90f464c1a4d5cb79252e40340d28ae115362c8438c87291356191432a89e928d63aa45a195e1074a033441a8f59095a3de41fd820521aa47c24d5cb791916244c8068ae115361ca48018c65259200242c584e31c591b7eb1f83a91d2e41da28bd70502ee5dd449181772e0a24e428b96f3022a05dcb8289390a2e02ec4918719144e5834bad933711024b5c38c8a2700462df45d18861146a322c8708657200612b455c8a730e52435c48989ab16ca1d2c116964e8a2f)) (q (ReplayFast.packedGroup 6 0x26149998029271a28dc4fc8015002600442d081770d2a299400e8f550c8a41c451d8da9119e120467a88a10a02350497a8fb494cb2364011917320ae23d24c2c9850ec2506a515ccdf09c6532c7f849c98ef61c5c3b947718efe1dc24c2c8a914f2530a3adc0150026004401d8091054a0a841c983bd079208149308f592625148662d92a8848b05243d7420d8dfa0282103c6951df503e6647875a80cb081c9998245041a26146c080f9271a0284032878725f23304bb18f972a564d6a032c015002600444f080a12afe360407c938d24c2019401d8b1701225d8c3c684e31c960f2c5329313274a4d6c7598a4313b612f49ab420d81f24e34a0d8245040e4ccc0098011002a01047eb930507260f2c1da83cd1f2e4d6c98980fd2ec633dc050820d225e22144d48521190a10aca2494c08a430054009801101f24e344cb893527fa4cfc4d34245840e4ccc47680f9271a004c00a801100822c5c307861514864c4cbb1824510e22724a0d8521041a1e044f08f97225e12f4a738cdd26b60cac07e839b13523a7c8cf49c9840e4ccc3b0c02322e629e447a42458026005400882072666183c521861511da2c5c04887611dee09123b0c01500260044a0d86350a43081c999860f07fa50aa122c0f9002a004c008803b012235b44c28521193e0f2c86f4207aec603e49c6801300220054032801d040e02841228ee3283509160098011002a019400e82070142162c07c86dd0da64e3401191730d2e00a44ef89dd201a27d4373864520e228ec4648e61113a1fa4bc14207930a506c00980150022081c521887d0e3e28ec44184811f7e269a103c01300220054032801d008208344f0858b01f24e342da8c9d134e008c0a2951e81f3004c008801500820244a898e9d0c1a1824784876101f208343c08a2b19ba0cac37e951e81f33a743b0886b15164d6c30493330026004400a80652ec61834989951314860ff48b9864701f227243c389e1097a3a0c2dc87b32742275c51d898d113e0fe420f838324c103e674e86092666004c00a80112a26290c1fe91730c8e2a2c9ad80a10c1a4c4cbb18065003a266c4c08031008a0e6c123900f147636a493080cd234a34bc9fa89cd13a6081c6648c3f12e638cc1b8827f048a03e2807c01500260044a8983fd28ad1d867848013002a0044a89876107fa45cca0488f48ec3004400987609e133a7443886090c1a004400980152a260f2c1e094f114553bde1da8ed188920e3a545cb170122335474e86090c1a004c00a80112a2601041da8ef7071e216c0bb84490dae0ff431a820d0f022a2a74ec0150022004c88e85a922e6544c5218041162e17fc74e86bb2666191c34a8065003a23546eb8ddb262649848d28d2713e63d54bb14e9d802a0044009911d0b5245cc573c8832835205e1e6887480cb024400a8013002200ec6a58f972a364d6c03288170142091c01191732ec62b9c9c684e30eb24d7c50880fd126a4c4c0148e9d26652b9e032802322e63c2447ac87f15e5019604880150026004401d8d4b1f2e23aca8d935b15ce49841e0938328de1e0cbb18065271a3dbca8988f51da23372032c0a1048e506c00a80130022138c3ac8a11126a403c4d38065230254ae67b9312a8df024400a8013002200ec6a58ae719ce49826a5c7891a952b9e19e941b00260054b0e952b028a45cc573938d0d5651bcb7a878329e31c64709546fa71a5d8c00980150022290ca8d833d008200ec394912f1d3a4ccc3238f2928dd2b9ebb18013002a0044a0d952b148658740a28f97067a00ec58b8ae713c200ac98983cd0c1a53c2573c013002a004402087831c26360c573552b9f2e546c9ad88eb002a004c008951323024e3498997632a564ccc3078de519ee0282a95d76311d64604989801100260054a89938d1f2e546c9ad80410d424fcca37d46f0141333e3c18cceaa3f211c4d4551b962e0054009809100220ed46d3838f1352112442355138c0a544a573c6d715cd544e2d0911caa1f08b4b7a54ff8b521292635c7e918d553ce9f2978e9dc7138c7718dfca9a717542a890609f833f041535455917a22fc35f9454a99732543ac549983421a42a13cbcf0cae305a7d8c3291f614e3e9d785b8a40717dc0e28b068d971b2c901888318054d3e06585baa407191c7b7938f097a4d3c2dc8b451a4e1a6c901538f91062ef29a7c647097a162c2dc89d31a4e38cc4f991e5269e2d829b1c329065a36eca279362a5df238497751998f020ca49c4942715dd3b6638b938f23313b5e60f84f304be1dec38b851d1d363b649de83331f0a3b5cbb4547d8aa20d9cab185cf0d15361e6c38860a8f702fc07385bb179d51c61dc91049e7743ac0d087251e75517e87581a10e4a1d3479dc55109363cec03752cf8b4a132c2eb90eb0e9936664758613079a375c967887b0de22f7c5de8c0b0f062d842718d99180551366ca97aca88b2c240118b24a87f1a8434b943b9726008c5c25421a49e4442a05d3eb2e914bbe2d086131d8627b4a3c94290aa21a3a8a5c60f25dd3f96034868e8e13305c34d8bea82e3452c0b88709288905c6391942102e2021c7f2513da27a305aa03c8570b5e49ac132919c958f2b1c0558cdca7ff15bc88d53ed90ae16bc2d893bd04b246729f4c93702653cbe26c8f2ea7b31fec42653cba16a2f429d7cbbb097a) (q (ReplayFast.packedGroup 6 0x2c5e38f8cfe95e7023475291350efe09a2573c87d18292a3646a8d00893f127c00d806d1ee52a2e946863b250e1b4c9d985531ce129961d691b0948707c41344a4186fe1ec251ece9b1dae097c60f8cad03860e34279946a9477008c51d87ab0f523c1c036892c9477008c3e887d3125a3c1c3d84a1b8d9e1b340bb49e19fba5b124e3c035006e26a61ba8ab4934f0f246d5499ba37a234c78d89859b4a000a4c0c443113501060208d6c91eb1c643e7889d0e8e154471148ad8c123842455c45b00051a0e450868312c9211e1e08d348fef154c2e847718ee222ca3fac3af06c5125e47084968ee3220c3f58be68ec317442e985530d191d6ea288746892f1054450875b092e008c33981448eb7105445084a50656005c4b28069033e310a24bc415113e22842aa84a5065634cc16b900900de125c0cf81f318851d4e1958415078e4eb41b083630572038c06c874105a601bc470889f0aaa22823a0c32b082a4534863463581d230ea290c647276d129620a8cec886346742518772808323241e08eb7083e31dc2188041153a1e32218c41f1d6e0f044648dc11b260b3e3a096428083010424588c1033644e2020c44d089636b424882dd064d00ee46a8f1b15f64de40324013884a227a001c0030082506a008c6110ba1000ea6080150026004460d8011002a004c6d4926100063e5c01d89e1042a01947e1918f145e37646e983a31112266c4c083d3014108761a3834303120b3c9c240a19aa61cbc546834703120b3c218403b802205dc050871f000601947e18015002636a493088a900762c5c54e92191352103c9398ced0c8a220c4d3821d0ce619e42358471148603c40a68e8b262511e61a485b882ef0104a0d80031f2e01947e18015002600440bb8a3b1b5249841d18867146a28b46458c3f08f24d6c7ab88ad190111e60088013002a0104a0d8883134e05dc51d84791352103c3a9969a88f3010442341b1873a468a0bbd5e9008301947e1804110ce05dc517404180063e5c0328fc3162e00540098091002201020bbc02322e623d46ec8dd3002a004c008817713c201947e180031f2e06c493083a3042a0e041a187b307f231c20d8c015002600446d44177802a004c0088177147636a40098015002206c4521802322e6000c0328fc30ec24ccc3239003095a05dc51d87cf0e3209443a6852f00da08c2128c7cf0e324a6a0d8d16f15e605de011945680830e4c1ce8ed1147900c66ee8ff0803b14848d9400382ee506c00880150026000c6d494c0800701947e180150026004493080030732094451e400382ee506c00a8013002222144d48003081e5302001c0150022004c4c2933302ee506c54580651f8621945168d1b04a24d6c00188851352269c51b89f9146a40340208091006206c43b8801d271a03f43508f14803b004c0088015003a09449ad8985266605dca0d826f133626042d484a50c6a5d8c34a877b1b6a162c80e89e103a20b2441591dd219506c60328fc302ee506c4328a2d1a3609449ad8c3f145e376400a8013002206c43ad8c8510fa22cc9c68a3b0d2a16a4b2b831f28fe11e23adc177283600540098011085621f451d875329922164520816d191d1d4e3ea8df888f31d6c521403182ee506c00a801100262a2c4d380150026004443e80311475000e93080651f862194128935b0022004c00a8a2f1bb200ec58b80912626000c1e483f906860d1410280bf053a11e40a6425182ee506c00a801300224fbcb0a4003802600540088cc114762b9c98983c924c22a2c4d3898502ee506c01d80910006390c44289a907de0fc4b058c8918ba01bc9398c3b21be058c2ce96548007004400980151516269c4c2933300ca3f0c0bb941b10ca28b468d842b00061a9c45980319cba2992001c1770856004400980151516269c4c2933300ca3f0ca0d8865145a346c00188b30d2a1a84a7f938c800705dca0d80651f8621945168c3f06e24c4c1e480110026005454589a71a3e28bc6ec899b007600c404888ab05e6094403d80031436177c3a98c450fed09460bb941b002a004c008803b01221fd43f880a12946271a001c2f306e20dcc137916d1fea000c0528d03068e0944102875103620a8a660c1772bd1322618f82d305392b9e98983c90022004c00a8a8b134e01947e18177283621945178dd910b232246d78ae702da21f400a8013002228ec647c21d223132260328fc302ee506c00a8013002200ec048887d1476120481c8a4308de1d6c14e904d0ef60814bb1879b13c12b9e98983c90022004c00a8a8b134e05dca0d8daf298229061f9885b10b2087452088a4951705dc5734a65988a0072106c6471a5d05de0328fc310c202440098015002201041069763145a347c5178dd91a4e008c8b98985266601947e18013002a0044020803b162e00a49c68a65262635ac1e48a430c8e16ec2dc80bf095a12f40a696f503c24c5454581770d2a3d744e383250f0a1d6a545c02322e62614999864700ca3f0c42b885b15164984a448c89068608143a687b31b26361c5794c89802a004c00883f919125c2c51d88cf1b26227a644c85b19112a2e42d822d2bed29965168d1f004645cc4c2933300524e345178d2700ca0054009801102462994521861f0c8e469488e85bb0b72498442d80bf097a543cafb4a65824628b468f802322e6) (ReplayFast.packedGroup 6 0x304c5dd8c01179a218464c91fe89031c7c1958c4d1e0e1ec44068f4688bb30545f68bcf0d6a140a06ec06b00d2107407194af0fcd021e1de841f010e03743ea8c3b0fae07840718f0306d259cca86832b065e020c24088cf112a068c52f848721f606fc22e817d0a5a2c3a52fc319052a0a4c60c81bd02991206248848b06320a5414993c71831076612e828d1952000a0afd44f0eea330404d40dd90b21c8439190ab1c91021e04380c281572d141cf8b92810f02c404283bd11ce037430f80ab010e057c00b8019065e16b4724885d0ebe571a0afc41f077a057c0ec8361043e020ca27909a83b3216c196952c82bf107c1de811b038606dc243829506c2216c9b14087883e0ca49c496110902045c10f8087269216ac42e40ab82be4e24848950d0156297a0afc8cf0162021406e877b11ce107c1de87b302be454c57981d9040a338456f4af3a2a60d8c1958ade83b302fc0ec415f81ba225447388cf083e0ef4b4a821f050e057c181c5b10b5e020a0afc89515e618ec296879f0f2e0c0c0af4af3a1ee1c7c42e8ea5065e000c041852d250d07660ec8bf516822e3c5ed90d517d2318c53841d99c82454c0ec8a2d1a3e1cbc5ea8b3b1e422e2206ec0dd15e50766397954881bb225420f83bd0e3e30ec0ec80dd19fe0d8442e821f0b56057a67fcc3b112a07640cb80dd017e1c7c73b88e711ca233c058841f010a0ef43d9885b065a0cac1ab815f289e3bf460c876d0fd21e5c25584ad1982121c1858cff1446340c41395ec9a07209c6084cff93a238d487a85bf179533060e3905483b31c7c73b8c3b083e0ef41b483632ce60cac197815f289e30643b981d705060762579c89511ce233c058841f077a1c7c61d8e7715e60d8cb39950d06560cbc0af8c1903ae068c0b38cc095e702c4467889511ce0ef4579885b06560ca41ab8efd1983454c56f4c198e3e000c6e2937c95e730ec06e81910e3e239c05888cf083e0ef41b0885d043e49ac0af915309461db43b9879904be0fd456fd53922ae213e5a28b9317be0e7c9b540b18f0218d2042c0b1031e1f54042463591c235b21bcc8e703be35e424540858162063c2a985550c6a0ef41bc808504b2087c3918dc910ba168c026829d08f611847888f468c6b03842d385d68903500c848437981620ef41b1836101c2087c042c3790107020c042437981621694390885c831f0ef48a39231261502c60c78379090218d405844818ef6154c268877f26962694058876501ce013481043798f020cbc196885b10b20de403685490aaa175c0738357009a120442290bd2ade02160438085000521161de87670ec60a7418c935289030cbc196885b10b2120470684ab11ce513c6234379a4621e043bf832f065a0ef405880e901ce30ec037804d063e408411d825d0ece00fc55b90bd0a52000c422884f06f2113487191bd2272121a1bcc85b0ba20de430188f0909f12440dc8c9286f30ca442d832b188e077c243842b2a7221845168c3f06f245d45cc4379909e2d145c980fd06f1213e44190b5170a34b45cd48458d1e46f47a3418f81620d5c19680e91876039c070871f077a4ef4427818f108924463cb876c909f154c422c06f009a38fa0c7c71f1cee216c036854926a612ac3b5804d054502c638f818f108a39dc0588fb30f99211642d85a70b4a57dc10f93bc8f9b0ef47cf955d2a9e1f9c3fd93528163063c1de8f9f0e3e1f3c61d800d0faa402472483692ce635dc42d832f090202c42eb84991bd61dcc407828315d6075c0ecc1a3037e121a0c7c3bd1f3e07640c787cd22de30ec00687d5201254341b481a31aee0a5424381bf08b91f360ec877b0efe0ef47cf871f23ce1f9c3e68553101e175c001909d10b61694afb821f010507663bd877f077a3e7c38f808d102209740ec91e70fce154c2eb85a50b4221120eccf9f0e3e1f548048e4910b61dd497885d6831f1dfc3c0877b03b20ef4001880f0f9a30ec0068ea11c92063cb398fa5065e120429491288f9b1dec3bf83bd1f3e1c7c8f387e726a6154cafb85d7043e169c2d28ade83b30ef47cf81df03ae076c61d8f8923ce154c48340c58f9a1f2460b90db0f9a03140ec8c1510c21dfc3fd832510a615ec3e48c170a0a2fe451b89f910fe2fb40b68565182e21fc5f68cb3109e1914a1385a30c81213e60b887f17da3d84b7c86428f9b03143bf87fb283903164728c1703b2213c3e387cd0a0a1dfc19287cb19821fec38f8c1512222c5c3b6825910fe2fb49358c1915e65a040624c1998062ef44308a2f10fe2fb4693800319fe513c36393c5183219146418bce99ff13dc2508c8f1fba337635a94da909f1dfc19287cb03b21fec38f884f23261db23e5c7fb0e3e1f2c42785430f51076647781d8991f059c32041d9864a1dfc3fd884d212e214c2c98d030006076464782590f9a1fec38f87b119ba391a0ecc77f0ff6214c2c9884d0a0a340c00187cd212e1c7c3b781d904b233fa681c71f122133fe0448cf50581337638f892d24d6337267ad13b0882123266ec15b1259330612f8c8f8efe2c5a644c215072a3d64691903e90f70f34306887a990b1e243099419009a3f041524c718f661ed473d8c16902f2fb43238bbd1d061ecc73d8f46900f1df440b4805900e20140014c4591ce35042454c1b8e3e201446c8ee70eba15bc752920f09d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc17d8002995f19f4b2644a58f9e1c648eb8caf094942563a4874f0e3637444524f33884e01a43e7927323ae558c1968f32a0eb0f0cb2144118dd610443735071883e239c45346d592561b5282ec8a120ea227a6bbc8771aee21d282acafb15fe41740014f0796d64574350802316f534de07e839b1a6e3c8277bcef71e0d40e61e69408a04323b430c41458e2e563c3ad814513550b3e16790588f4713cc3d1475b80361c74bbe4255821609543ad80828dab16cc36a4ef58f0e3bd2807c7c91d6d3ffe44e91a9113d3f0e6e090049f6b0cb41978082952b3ed421284271b262a527dac8cd1f693f060718fc0952b401c54a4fc1875a0d8a252d47d1149002e25287cf1c1a33b400581a118713ed644f88a10fca401a7d9c7170f9e26aa51cc7e514713a7e35f8e9e9f3f03b41b14f978aee1b4a7b9c8e1193d3cce195832f1e32126c0414ccf8e32333a76fc787009a3b7a784c48b09220be41934f078e321f3c676889d034201bc16f945f256d3bf638c87af2ede2abc89b868924e53bee38f8779246a487c3e78497226e1d1c45295370d124a6277bc7d5113a3b46651855104a13a7e360800285370a6c41781ff06730ce40414e9d876e514a746c01b0e464672669c60f19a5037e5d480df10e60cf4730c8ed2431037e7308ba90e323a343a38749099a132c115822100de020c06f85d30d0e5762746cba90e52477caec4e71879621e2730cba90b4645c2728c7190e8e1d24bb78aaf20c615c43d54a19867a300c1e58e510b4628647308e7123be305a738c33d1ca2168c7954e61857e1c643a38df920c61cf2728c719250624bc8db83390996020a725d02f236d03560998135014a0352720c51d0ee64674a91909490031ffc40080029c7f5dbc3a64e399c72103c5d4956d22e138e64708cec9c5b1de479988fc9c4737046f34a699d3228bc6ec80cd0f7238e406683a514d21cac093834b031a4e7270bc7ed2cd22092708c32b07e937e642b8deb8f5615c43d74703901e1c0a6f1c8570b5616a46eec7ab0f6215242974dc58ada1ec26e0c5ad0b56020a6d7c5df0bc61a5c85a4dab8762369a64bc44f192d054e30983c701ce054a6d4cbcf06fb184c1be4da588822bda6c0c185137935e63238bec986b30d49214d7790d6383472886829ad70ce49694d4f976e320c5fe4cff8f0e46aa639cc73279929463678002902f204c001468985721a2414483cb081e39ec47087b30aaa4a2c6c7868b0856110c0cd849106160c9467f881717da2f845f387eb14a22ebc8569341028529465f387eb0ee229448068d33a7762eba40bc8172675348e4418b7a902f0a2415c868911c239ec2aa840f2516110c15c8e7b1106205c8ef4cff97ca220c6054cdba276238466d4c59881e510473d88e111361f549454af38c1e2bcc2e9923b0e87037c041473793d2316404145e98c1a21c4302805d0ef221ac1948737283e24049979417010608bc3a185e90bde12ac6818cff290a4ab42474d03a1fa07a267fc529280533062d78d4e99330afcb544c4d910a2e720bbc44d089605da60cc8d71d192c1e39084f30bf21ae42fe92030bf12bce7b3935095bf41643a48747045e13340374a4b800609a47524a4185c208ca488d135160d211638f880d14821bf23e6c71f011a203c70b44f18e3e1524496891086af03741ab94e9028a1e046b688d5010e3d1a0a2c7811ada2354092871f010e02140a2926b1ffe21740418c190a5a4a1c2aa936f0f990d5e3c080dd0e3e021c04283bd083a48c487584090a920d5c626885d0b625d6493543578f0235b40ecc8d51e8d050e6018bef0d362f8a06ec08701ba00fc91890eb081215240a187811ada561c46a8f470f021c7c62693ed10b9050e01f92310a9210248758085010e037482c87b30286313401181d921b62b7a0ecc7b32c1a02fc1ab8c13177630044308a2f1ba607621abc02321b5076689691fe828710240a1817b978221fc5e64143828621845178dd3211e2eec7488c008287423c609403f877a05ec06c803f01060cb48e5403f807e05ec251814306ae319a0a1c03f09e21284251808701ba41641de8143101a20443b1876b00060a7c18f91e7250e3d1a0a1c3bd007e05ec38f81d90ede0d8425084f100361c7c04383bd06561ec4559912905fe211418c814283b300fc250801b04ba378c1959128807f05ec06c8085010e037482c916b0e3e0ef40ec880f15e61dd412c803f0a5242f41b041d982f60364042808701ba41648b5871f14961db43ba825d04b200fc0ec8003156e11347a34c639782310e4438b9695bf304c5e693af1c71292e0bd8085010e037482c916b0f2e203440880030e3e0ef4525836110b642f4ab74a4b8e3e087c1ab8f6110b9120622083ee82f71c7c1de83690902076c0bd8af30a07203c22ec811000505ee24081db03ce0ef404380dd1f1215241b4820520b23e7c8f39673010a1c7c3d9817b011a203c278857326a61ec40418a4b18860b04281904b10fa11720bdd673077a1c7c0018adf10220c6412e8125161e0af424488f10046438c0bd86d3289e16b471695c289030ef404380dd1f1215241b490591f3e479c38f848106320a5414182930ede14740a6880d0006588c7a34af38eda0a1c3ba4adf8e3e0bfc587800289030ef4243967309020d8a17fcf0705fe297e22080028a07) (ReplayFast.packedGroup 6 0x2fe45e78bed041a2d120d6c5a90b5618246c188ed25f221dc1e581ad027a1df43c182ad09f211fc35e80030b5a08e4036852f22a116b60018dc110b6215c61c447f827a23b46c186090b4216a42d685ff22ce06dc38787130b2a2124a4c8e4e855b16842d485ad01161ae42c9811b0bfe1c4c385857508fe0794348855510a106b630488ed10ee0f2c97c8d830b5a318c54e878d1ad606b435c883a835b356c6e0885b10ae000c131820320f60ab42f890071f4611d40d64d6b847248bcbb34c638076318a6adc08b03be1af47d14c638b523d1a41dc08b1075318642d8857232d30e689988dc98571b3474348dd9b8246446f148b59026205400148438b5a16ac42b85f10d9e22d4afe483b89ea046c2ff40b59af22f3a02ec5ed016a01744708ef68b3f17e42fe81c52206387436b405d816a0d3c38c813d092e002c464886d10d6356c02e8dc1125e40642fc85fd065e4d6205ac34f0ef21f3c09e86050b4239ac49788c9016a4f04075909f092e30e205ac7790e32132c98380b5202e0ccc0ff811b0f5e1eac04492b8869f1f3c2f688ad243e20ec42186050b4221e4497834f03ea167c61592bd1ca1210e38c87cf0e8e487c91a9537092e4a6241dc7190f9e1d1c90f84cb0992126c91a84971df917b696a8787115a561c2f785ed0e36013441d87cf243e1d1c264849b1df920ee3c39521078a3ec2340c71d292117b63c386810bd91f7e3c39587009a5482340c7190f0e35ac99e80828bdf4b5438b85ef1ad61a04a4980828d0317bc24b92d50f0e22b4344801b0e2e3bec3e784c91ce631842ab45ef8f0e17b696a92348af30ca4197944f2725153609e860f209e21da239c4df0a1104f646e9057227204f2100c4e320463a3a09ec13d225a318a09ed00f21fa11cc2da912d0f1240d446e813d079a080473d889d0c8a455c87a413da06a11cc80790fd0f1216d4994813d225a220c88e442987160e24868801704d504f61da847311ba080444f889d027a1a046a0413d91ba11cc1da8201113a33bc2da912d0efa1e2409e910908523ffc651854d0fbe3c142f681190bde000c6d685791076123a3efc47311ba0ed410084471002416a100c7df108635042c78490827b44b42da915d076a237467784730c3245d479e813d0402416c3ef88431a821242100c8dd076a42ac23987891136122c2478d411086328c1004f3da2ea0ed42da912d08e61df43c488dd1e7a22747ff905b0a9a3c1418e95029e7b237467785b50c3238040f0847310860ed42da8789009e237479e8ff70921416e2da912d11ba227c44e8fff08c2416a8bac8dd19de11cc2da86190efa0ed43c491750ffe44ba8bac307060a42ac09e838ea25f000c08784471e0943f62398789130244b446e976521fa000c40488bf0b6a4f248ae8c9b0ade44ba87ec8dd21f945b60e29250a2bb01b4034868b2cf545363229028a2731f2473d512f8f923c2a896c4730efa2374b5383fca23b22ac5c250fd8ffa49a2455cbe3175e2d4c5b68b3719122f02239c7c908e502ee10a820c81534f2405480bb115502f605e8082815302a474f933092b72df44ad8b96a1f72ebc7418bc0a1ef2e547418b96a1eb300cbb08bcea16b4a8430c447391ba227444f81a110e611cc03782db10aa1bfc50a447391ba21d4239976ca06b1e0c46e88f49b8f0c1417b884c9a43235437046bf865610549fc83f5015a06443a0457f91821134001456983ce23bc2484459865224ac0898ea9206910a6044857e85eb02ec84d412f863a112c247410b82162d4c0978887169504be17a8b5522b210f41c98b47074a2ca419891b116a2042c5a9927101e604ba085c2f5168e0e9459491590726008c90c8b4b066210f4214810b071510a617a802322b22d1c90c8b4b087a10a422c8569285a05b42828d208ad30bd40118b6124322d2c207887d16bd116617a802324322d2c8ac842908b21afc5af445991ca5282214c2f5168e0e94594839922b20e4c2b48429004648645a5833108b22d7c2078a5502da05d48f48c5d187634868668d952a5d31164308d211b69116617a839322b22d1c1cc83a5165242d4214c56916b62d545a98429022651949388b4b2432420c782830508b222fc34a88cf1b8d10a65a98b5b16aa2d4434b842906622d2c90c8c451b8f2d7c3258f5d169931162b488cf1f9a22fc2bb86d303b63112214cb5516a62d442b4842913ea21fc5af90f524322d2c2078dc6a1eb233c7e68ea921ab3e5c45f4dc796a61a5c5ad82d1039636d45a6442993ba46144ff42f5968e0e4c8ac83a50852239c5af88db0d7d0b46198848705ea0b441f742f586620c9c17a83ee88532ca40f384290ad23116247848b0ad20b6c79192ad188a22fc5b04c458ad22214bd28b4a8ad3112421e8b61110a2d2a214cb2903ce42ac2148c450c223d9c1918491091e43ac22380030b2615a43894c459652079c2148c4516be371c03680690d2242d601186be9b8f31145af945d10fe2d4a622cdc7200d1afe43e8b608853079c8558c450d7e000c223810f0916123c16d804f029a067493884288d7f079c2c987110d661afc7a34c4583ce42ac85a8dc70006164c388856f0aee43542458c45081e1f7c1004dc78842371a86ac7c9114e11842b450b583ce111c62286810fbe2272855c31d2949426e74f8e4c85f711247e691bd117e)) (q (ReplayFast.packedGroup 6 0x217431c8103101e485428e40ef8fa6517438c80ef0b4616a41fe877902b618fc3cb817082b71adc3598633020701948c88b0e81df1f4ca2e90590c8218f4a7d815b0f2e1ac4001810307fa5ac4077914a8207006c131810281df41640cb87d328ba53ec3e887c701de183c2cc88ed0e29037e06f8b7a8203040476182b8820339cc08086b70d6641640b687d328ba000c0c6852d0fa244ec14d418d9dee53643204101804606345738ec3031a008c3e787c71d0e39cc82c87d10f661c6477c810110fa2fe4a138d868203008c08095cb10fa549a080c16d02fe56b41fc8c99004631fc0e3810111721b6400185a91b660a6a080c1c707f21a54011864519e620bc0018d9b020133ce31486450d2a008c19c83e702021ec4183953c98ff0fe434a802307e60fc415e879f10b60ce4320953d0c8a04064328a2f145a28dc6938dd91a3e27e443e8cf31d2a58146088b7b17f22e4c5ef8ad31eba040463f89b29df3008c8494ef79f26503c6594ec3a0b205b43e98ec2831b3a1c3e787c71ce641640b687d30fa2303c5fb8c13031a2f34761c5a31fba1904296892f867224ba0c6cae10046305c5bc8a9b0d2a05fc76195cb17220e644328a2f145a28dc6ec8d1b187e27e480e8ef70c8a19545908a9b07a605fc0c682cb270906365bc8b9107325ea41a380bf03193bde37586e71522160c95782cb2ebe26f2761c69502da3b0cad68b909d872b840118c1702fe0e6441a8865168628bc5168a371bb2346c61f89f9068a407405f818d0c8a1bac3738a910b0626f2739d05902da1f44739913b193139ce82c816d19820ce43e987cf0e6e39cc04190eb033e16c48624e87a0b205b43e987d11f423b0c64c879f1d0e190c66085b101053a1e82c816d0fa23e8464c832b105e228c74380029d871c64a5d96849d0f0caca8c892e9ce71cdca8c852b0c8606540ba806f0a36020a19cc337067139c607491188e83067c804867301c20b4c3a04e51883e383444f819f1875393e2aa848b0912066c16e806e908b1c7c55988449c5310d417988b29367177c2dc86eb0dce4b6c0e9855b12a626cc2614df990b20e340fe941684ab0954a0b4cff81c65432551c88717451d4e07990dc831b07849ee4185830a063437541ad976e06b46068c050dba176c4308a2d1a3e00a45f3802329be3a3a0d6c753180a2edc6fc8bc907fa2f9c0d6860d0c2a2f645f986470d2e3ca45fe8aa311c233fc5db83fd17ce1a5c5e48c050c8e3ca45fe8c1d1bab030c77b41ad983a238460e8df90ea624346ea81ac9c3b23b46eb4e1981ca19d42e94df99b5a46fc6074de38b4a1a1480487d72b820ad46fc852e9b5b222460ecc0f10fe3be40118be682a7039c1e38613009e3b0c7cc8153036e30743838121264e0cbc26693612e5e0d92383c5a10e0e3dba60ec153078e184c7cc81b7183a51e40904d7982264c1a6a7c61310f134c60b189a523a5167e34785470aaa1ea4925859e995b0e548e34417a596105c62d90091139260654585d08ea71d4c47089811df11d4e4c08ef913020f342d68b5b23022f247fd8c112bda2ff45db84bd1cf601f43a987b30c8a2dd46a78d3122ed260601188d5195a303c2d689811e0132b6011887f17cd2a8e8cd8be6821b04349a44707878e1834a1492ef0e0e3e62387c60d079a21e4387800f28e6335cacb944f0bfa53bc83d94f28e1f1c3c3af97948bef006c2798ed882bf0eec089815f10b638a46e0415f877618348e18c2109ea17dc0e3815f10b23e9a2fbcaa30bed057e3068c2109ea470c0e38fa7195a0ccc19a815e9ad7488428e9135070e40da691c41d090d17dea2785f71f0932c60e3922098e31e241e586f111d60c94642808d1cc9318e3028e708ed321643b4870e987339d42379090936f3a3486f42378f020ee411b49b1970e50fc5c148498c263862007c5a90c1a0444007483b8f020ee4877804d046f4c6473a82d9046d1c4e42c8579865a15e2387c7210e46020a385c59d2242022c77f45e789e642fa2d6c3cf235d13ae3768fbb1e410ab689890090fca4e5a0d6c8731dee1e320aec6bb117904a602d8dd723b64c8c476977080b706b402d803b266a2fe202dc03b0b42016c5e78dc10b5616a415685ad17da2d148d28d2713e62ef4608858b016a1b9c37786990d3a179c09484eb181504a60e88bcf234a274c719900d13ae2ef4608858b164a2b9454f81eb27762094164869116c2148460186b518e2477458d92c30a262ea426e88f3025205749d84691861a26c48f245e78076016c5a285a90b4202d45e782ad0b5a2fb48d28d2713e62ef4608858b0dde0744373869d0d322c945728a9f09d6302c3f789250bce300c02e8f468bcf4b0c74144eb8076016c2d48f4700761684470805d1b1e4ca202dc5a90b4243242d485a100760ab42d681ad11062cdc02d864523da050e470902880b716a45d78be70b162c245648a830b4216ac6e088570bb63a4c4e689d31a4e332480689f30dce1bbc35386a503a2016c5a983cb0a42179c0a18be521f61fac6fb92c3239e20aa02dc58b1d26349c4f986ef03a21b9c35286a713a638cc8068b0915922a0c1d0802b23ca2f8c25684b900b626dc27587eb104a47ec697405b80b624142f8c7f30591179e6e08cb10bce39f22d6cd2316d914863c3868088ff1a6c29042ad8b5204f401d8f468473) (q (ReplayFast.packedGroup 6 0x58401e867f0c061634090403d82aa05842d085b50f8e1f3c1e38c0f1812059c5f58b2115c22a6c82c817f0f661c643948bf70b321fa4aef87ef0fda0bac28086450c9200f43038b43208a2eec5178a35146e162c6ec900d1c6627e4416830b08221a5436686ed02ee072c0e78c29135a312c262830f058a0b1c0968b5f068614cc5bc44118f8e1f3caef87e921c21124825844d08225d1201ec7190a0216840b387d1247600f449784f908224dc22cccbf7208a2eec22fd2e314690bae2d087c70f9e303c38c87e92bbe1404175869521c21124825844d0822170430086071b7510460b387d10e3224b451d81ff0f610bae5fb937b182505863e387cf078e304c0aa85db181e30240b38beb16422b8482c817f0fa21ecc5e6816117ee21848f68a2f146a28dc693900d191627e47a3841108560bac87086950dd606a4443902685d7400c5908ae115362094413858305d6166437581a9137a4abc22f830f16bd166641382eb104a160c34e8ff519c647f2208c7cf1826218451b89f9146a40345178d27179a059c8f687cf02ce2fac6098bf70f8e303c5708a9b20b205fc3e887b30b323a2c22f8b7916be16cc413830f061a47c434e84108b671f3c0b38beb0e321fa42d986cf0d9a23744438c91174d16ce60990e10892498c5c84599981e2b840bf87b317763d542c58edd0ac61a74bbf41618f9e05540b381610b1b236c7a34533877a348a22fce8b0b762de405f955c82c33d1c9908afb228105563e78bdd078e304c0aa8b43181241145168d1f02c22e441cf80fd006300c45dd41618f9e059c5f58bdd1106305c22f81610bc21a54abe41618f9e0f1c60988610f9e2f740aa8b4301ee03ec0b38beb1812337c22f86dd0f8e303c5908ae120b205fc3d98a2f146a25748068c8b1106305c29988250b1a299c3aa85dd02c1163617385379d3e55f20b0cc29120a25444e581608a671fa446d945482c3163429985370c4a221c0b0445f8f9e059c21483c71d5641120aac7cf078e304c0b3815508525a920b5c16b182d078e04680890da61b120aac7cf17ba059c5f58c09078e304c3e390590fa216640aa861103c62e444418c17049f236c2d841e3979a21845ee8c0917762c8454d8a2f146a28b46938c8b1a3e28acad784af0c4616e20aac0f303c60554972819f0242236c22f41559776138c5af804f02aa0e4c1d98867049e2e422d8caff213516663e78bdd18262eec6f78ff088bf220c60b442997d62fdc34b8bdc828f051c5f643c78f9e059c07183cb1d463d1a130c87d17d906661e5910481bf286406f4157910a2e6a0a3cbe717ca2f849518bae81c7038c2d8412183ca4b9a071c1990242051c3e781671336038c3e987c70e32235478d9043065e00ec193869504c2117c45f87e9211e055a0ccc03b13361f4c3e887c703310d4680885f8824300ec0a380e313361f4c82c87d10f8e1c64090819991aa3c6c19381988243186446a8f1b03c20f3419783271e12123c0ce844d216a000c090801712910cbe46a8f1b117a2304409844d00c9098678d91eb00063e5c4a4856f0b6634ec42e419991aa3ab4690913b23d63e5a0a3c14711aa41520a3c31301c6266c3e987d10f9e1f1c30c83bb11aa3c6c22483271925038e82c8719028e038c28085a10c0a0ccc19a909f0996405a071c1470e320cbc30980e310b6169c2d2808306a22a344358871033222f445f8a61023a09842b7845324290d4640a88132a022a34435887108522302071c32f028e266c07187d30e32401442e9285066a020c26591b710d60d44409879709fa0f521a8cd3b117e14a4a2d432f828e0c4e46a8cee859f3a3c5d741998112116c45f88c710da10a20a3c8d51336059c82c87cf0b32051c46088bf0d2a1fa440987990f2e3e5c27e81c107aa055c847833907ed055e6048b9116be2f745dd84e3048e03e20a3d0590b32266c07181670f9e1f1c02584431e3611340018813117a1a54a8b81471812052e5c88b5f17ba2d0c67b8bba828f3ac40a389dd13ea52c40a58b6f16da192c7aa414b91022e845978b4b27e62df20a3caa10626178474780fd166104fe57f845b1309038e2d8899b0c660cac19485b102ce1f4c82c87c70e32038c1e29521045a3b7c8828ef50f0e1f7c0a5813f028e0da41a8874b032654dc69d87e9102a204c45b8d4281c718cc196832f0106216c2d887d320b21f1c07180e90996175c875819b0782235478440e38c660cbc19485b10e2a0f1c0278d6902ae0f1c82c80e3059e0664a59814d10d643020abc3c720b2038c3068d9702ae066416747158b6200ec30c957e8c675d0c1e086328db3234c46088bf102a3a7a319c7190c6616c442e88790cce21d46e088d30c321a3684e90d3010518ce3e987d11e0516c63e781671e8d166630285a11aea1cfc84f429b8fd63d5a131d42717f107ee94992850105065e32b8e92831b0f2c73e416b8fd605ac5fb4171982e2fdc60495df02d72f74ba88bba82cf1f3c01181012aed056e89192b2820705ac04140ef8fa6517482c871901de005c00c85b102d618f4a7d8af30d621adc1fe87791cc503be3e9945d0e3203bc04185af13d214b49b68af307fa1de41808b0e81df416408180ef02b60ff4074914a82b7089c196871910ba1de42d1909882071f4ca2e810120b21f4438c868d02ce452c1fe877903f6) (ReplayFast.packedGroup 6 0x4fc38b877903da2df44c68ba710fe177236cca7d17522e545798ba319b62e5c4f5813f173228645ce86a11eaa27d44e885b9097a2e7c36c8a4e94fb27840f68b7d027e232455345dd973617744ebc16703f62c7c3a4498d827e1de466d92348bc71e045778f4506660ca4026823684e72bcc5d181ed16fa336c5cb89eb027e12f42c585b913a6349c71989f323ca2a64597815f173107b666d8b97027e07b45ca8779173e12f44f585b90bc604fc0f6877915e62e8c66d8b9713a6349c4f98e33172a2e7c25e8781169627ac2c58f5523ca1a54597832f1752436c3508ba723b62e620f6cd8319b62e5c6a68b2f19122e64aaf89eb027e1d4457c8ab916ca03341cb8e93139a275c61f8d1f126e26341ba931b151204c453e975f03da3fd4139923c9913350c5cf8d4d165e336c5cb8b951b062d946448b4b079650245d3803b21b5360e31a89e09a870dac5798ba3027e360c5ce8b950b16350c5d386351ee617dc09f871719b632dc1028d4d165e2e545a58045172e2d94709975f03e226243b98d879c6649ba6a6cd4320722e9a6a1c88913c134ee4758e2c99cb183c9f841fb8e3e07ea66fcd7104762c5a66dccdb20ae278266dc8e113c11be637c91e4997f0ebc194838919aa070c7624c31865243bc42e872101052a863078fd693d728644f54a3b8c26523a4f5c9eb14762ea24f5c9eb172e2e740118b9b0c9645bc5d34a3b94762e9c532c8e1229928ee45490da93d716d42f186dd0c8e2a84b1246d98ef248d22f1ca19173916c67da902489ff3ed442e407f8b7a01fc09843778c8e400209fcb950db22e5c1fe8b9b0b622e8409f8ba3027a1e0c9268ba716fa19441bb8d8323422e64aaf84e30bc6276c69397a10b710dde2d8813f17461b641fe8b9b172e23ac3c18b9d14ca2cbc27f887516ca0e4c1068313840a333a09fc6d90b6230c409f8b9d14ca28ec30c831306ed04fe476813f06ee14861e68cbe86ef2df45d08b9518622e6427186d9172e16c4597804d1d660ddc4ed87870a420f2ca908dd91bd22d94102975e827f23b436c83fd173604fc4418ba886ef2e545978b4b008a2e642718af91572091c1cd8fad1d660ddc4a389df13d6409c9324c318db20ff48ab803b17511b662d88ba119b62d2c618835f076a49345ce8ba314ca2cbc36c860519bd1b666728b94827f04fc36c4d238b4658fa679c117260d33965cc8a3b2842353266fcd3513c130c651d804b172a336c5a58b7d17422cbc67b8c3099b70f2c2d88ea31475325e38d808299273eec01448d391a250622d8c8d300462e6c2d8916f10fe2e9a63fd2cb1c423832591c4ad01d52c1e475887291a743645d391bf0b630ff42d885cda2ae2ea22d8c3fd17362e5c5cf8ba1172a2bcc5d18b23174e234c2d886470b9916c64648b97097a3a0c2dc87b313ae227c4c683f90b622e745838c3180762e622d8c5b11d02256a591cb97173e2c8c32890f691a72bcc5d18b9507fa2e6c5cb8b9f1742234c5ce8b0726462e62469c8d322d12c1e3238f6a95e704f44f04ae791d621da532c3cd14ca1e0c6724a6597422e8c5328b9707fa2e6c323915717524c8c5cc900117292a867748b9a94cb012c51dcba91476455a530cb9500522e6251dc0232eed123e0f383b3091d286653c89e1974e55dc011908e9397597ca45483981c221722cdc8852746166c2e6ca791739166e8ab93a30ce6168c4428a7315f221f436e89cb13c24e6ca8a80bf2b7a14942cd85cd1cf21a5451587b302ce30ec50c8b9f02fe20e47788b652d7e218492a8217146e27e42038349239928ae33994f893c319cc2568a1923de229444e816313c22d94b5f83f91aa6350423d8205099a0134153952894331ecc0b38ccb173d272e8ab93a30ce6168c5d189cb0bae174c2568b950c0e21842c58b99145e28d45168a370d42374c7198d1f13f236d428985e10396010c079814d13c21ecc0b394fc93c3229423b889c939719cc2d180e52b7a26b661d965092bb347c36445638ac625724c2c58b1dba20b42ae895d85da2492385d6672eba01ac292870a920b3ed41b348c58a463c6212dcdc11256241412d90848cc30c9446c84491bfe198446281b726fd198622483b10911171e2e3822701e1032e33080cb1cfd254635393d68b6323342d846f39d3e2302042c08526850c5e33d8f670de61bd418b49058c16470a46ed3a50c0a1b4a45bc0f110b921c65fb858b181d21b6b2c959a8bd348142f448458b6a3fca2e6c6730b991f7e011944c8e97008cb644715804656ca362c0f115e51a4e2d189e08d03195c6c3467f86661a4a327cfb52e8118ce1b5908286a316ac1a8462d901a2112290c01b0a41188e00d868086af4e0c1ab45dd8b52501a2d9c3331c79169e2d18e188b3305846f1458d86523f0225cccdb288110462d58b06866b16bc61842eb8b4641da163cfaf0671073e1988c9682fb0ca45324179901a3d020b0c62d060503c62d2816081c30ccc078408381c2020a0b4c169010505be0b78082822f045c04140d781ae020a06dc0db0105036606c808282eb05d404140b98172020a057c0af010505862d38082815b02b404140f1866a020a05bc0b70105028e0518082803300640784155803205e2096c01902f9005e00b81788237005c08d411d802e0472090c64f0972400a01ec1550f9e059c82c87d10f8e)))) (q (q (ReplayFast.packedGroup 6 0x2fe45de8b45095a15442879061138638cc05f8e1b126e27dc09880f30bf61a54820925e828716843028645278241849468e1b09321c7cacb95bd028644f2236c52108da191497893c08a43168430291f90bfa07146f1446d96c22d145c9839b0b4218145de804502522fe426c846d1822162c28889b9138638cc664893713ee441c27984d10baa02fc09880f31f2217ea236c4d916c2300c5c985a10c0a2c7c5bd9041220e32b4505412996c22ef40948c1111d211b4672860f181614846f08153168a2c7c7434521977a2d840948c1108da339460588e911fa2f7c5038b45230e1482503cc1119ca302c1af8e8691fb2d845bd8129182211b46698783180608546728c0b0c1e23a45de8877072623f45a280eb008a12b4503824706be2e4a47ec46d02523044474918088db04a460888e908da37941fe8129182204f47a3446d979e04a4608813d182e23a45de8b610c1218545ef8b4508da302c1fe8e8717da194447e8b7b222e0ebc3c1890118061ad41028fca91fb304409e8c1709c63a82236cb61177a18545a280450c122f7c5e7812918221df49c18b7b265203341d087171c8246d4256807f01fa0a2c5c9412991da04a206fcb7b18061de406f8d72825304a430792f91cfa300c094860f11fa302c2368bdf16c214865c98bbd230233dc5a2446d9cfa300c094860f11fa3a0c236412999b6182497c8e7d1806336c30488fd07fa2fb443b839301c6302c5de8bcf0a422d145b080451d06305c38c86dd1726091c9028b7b02520334873893f27ea04fc10280f3125e453c3a64cdb9cfa300c7418cdb1a021de41fe8f469d4319441da83a121ce3a4c09f89cd1b4e347c7e44cdb977a14845a28e7d18061c645b08e8718161de430d8e4119b646d417e9537161d3a1e5ef8cf717253a0e46f8e6b1ba939f673e881d0f6a3a0a663c4ad0e522ef415e8fdf0fd220446638c0a9d0722243948bbd21b63d1c15c85a30cd253ecba48253095a4a345ef872d2c7a27f40018cc9057a3f7c3f4881114ce302a740cc55193139f653c8c168ae31eac3d785710a5d15364cd854d1e8d39ce899881a889f0fbc228844f0005398e6088edd17f138f61e291049c4323841e0841f091212440dc8ea103d13866256882e8df7023404486d30df5353e1dd8d4e89d72f7c8a984ea8107020c1b14de997be56045c94d9f90b21c8c39080831eed345619c875e8a9b237c2a64d0d9ba6349c8b1873099b329c45c84c978e721752611c60f184621e2618cc312939323641d86712d3520ee198946710752c4eaef8c089077168c80292850e6e05d40e78641265a000caa2903c8bef1de42fb482f8ef246521a6c34d13e916c64448f46852f162c14b41258c121814306812516260ae409f80490af24862092c645162616c402485a9105e013458982b900921e042d486450e3e049481288050c7a52fc05c81f504b24e9a2d8c0490f0201341e29033100a27a438f85b08af31c7c8128fb50af214b42798d15217920be4c6883a864f0c9c417863d0c82273e2b78002864f05cc64642db88920ecc0f3848f09160b6c1938f232de12416302877901d5171e2e3822f1b3e17541b184cb1f69171e1b285c706d11fd6412882d058a0bb4865475f9f7e0ae2346cf93203e36fc0b9845c8cfb1c7c879868c8cf70ca43fa45c790b24b3c7da44758b8e1096804842508e9171e2e3867b1b2603a421385d70e8a132c482467b8cfa19ec35e874d06ba229235ec71d192d19f62e385d70cf71334b3344758d0e40246c9822f08ea0d9c42c8fb50afb132c3a64475a01208bc3438d930b9e1d34a8e8c96869733641a543178d3219242be86e684e735cc99f425391da168470e860904a634342fe86bd04e637a46f9867a84a70c5c1398252862f168430492f284a7182443b8d751542168470e899b04a612b424c941525e2386c8e994ab0f021d7c23a88a72b2e04fca9a887d16c2305c6018b9316f6273c60842538c122a842d08e1d133603ac2e8909f09ea13cc33e82532bf2356c65d8003062e5e2c09f45b38ebe16ca6f4c5a10c1234342fe86bd1bc737ccb9684d10ba916ce27984fe84b716cc12d401d91be0072236c609133611b47a34db38e3e565a6cec19d07e511b6358846c9b071a541974d4daeae2cac1cd8b629a8712648db4cdba34e3902644c885027d1ab65ef8c0b290a367411d80f326bd03ee35680fb0bc130d61d693609847058cba44b1f8c0a4052528c6cd14a12bbe2c98590951305d405e483f9d3e22f20efc1df11de20fc2ca8cf48d831b0454443879dda045c1c387210ee90be617c8002958f1dfc12f93d08b2323642c848058d8e1b0c001467b8cf6418218ec8ef100a4fdc18e4a89889a4f3a18ec80500060c744264461876e1182086ca7d0bfa17e4088810d122129f642b8c231b8111860898c35248613cc07043dba46211841ed4a4f888a111c00142b386520aca20dc8eb27060ca4036841b064653dc76782231a06505c1af8ac690073a7c46146e191b2200c3704a1b943606f400b4a1b816606f40aa49eb8c0613d42fc49a78ef6413236ccb65027e2e94aac8b7c8bbb079c47789a683db05dc50d88c0827f07b45be86d9027e09ce30492f8827f04fc0f68b7d0db2057c2ee827318c220ee8cc883a84e72e542ee8b9f14fa2ea45ce8273169526361dc8a3c8bbb) (ReplayFast.packedGroup 6 0x598c5de93e308823d7473180030d2a1fa4b4847d382ce5eaa3e0c71b01b11efe26191ad09811be63e78ced23ae2274a2f8dd08dc70c0c0d0819d191e14b405e46adaaf658bc1c546938cd205cc35b8e788cf7036c2ea441b80361c9c2b843db90fa2faa11ecf47039f0ae4abb41299b82217208ec1cf08a2000a05ac43d18b1017619c885c805b04a45b08bbd00ba02d45a2802d16f60f0411e86e318163a1c1ed89b9199237ec11d8cd5290a32fc223811d0c9d0f6e0168b7b16c22ef4094805d016a08f45a286e318163a1c1948bf907821be478b8bdf09c6011488885110a1e30442bd84ad11d61a4c3568a4f088e14143ff83db083619ec03785cb0a3e155a37ccc03177a2f7c5e786b50df234344ed46e3a70611b41c0c71f237e3cc42d18c912aed08f61e08b45177a2fe41c087170ef235cc11e861887032f7c6058e87249a3044a108bed1a460ff211eceeb15bd00b605a8b450252017419e802d26522f3c5ef8bbd17f238e460b8197139a347c37c8d3b08d900b601691bf182d00b6016871916c202d45a283a1067a2ef4022805d17be04a45fc823d0f660e044dc89c31a3e243c3718c0b00523a1cab58bed0b464012371c7791c821d2411d8f68870302d45a2812917f22ef402e8bdf16c21b8c608858b22220e048f246e396c22ef405a8b45008a01743df8bde847b22240168b61177a02d45a28045025201745ef823d13821b8c3dfd4b52f465b52371cbf91822162c798911123ca059c1c0ce19181508f6444802d0e320cf45de812917f228a44c5838118223cc476e81670fd208f4bd54381805a1c645b080b5168a0e8419e805d177a1f1c66796d5040a2abc26584cd199a2bcc3d585710ff6168c60590051d0d00b65b080b5168a0e845de804500ba2f7c0948b25153e300c10a91bf182e23f440e86e3140a25d44c5828104fa00b41c082e90f7e1f0447c46e3977a01745ef8b61025202d45a28c03237e23f4a5a8c170fa60e8419e804517f2372c4e089350a22143c25689770f66260434a92b522a61b8c44081350266428c57980bf01e6208415b82c7172631249428a8893032ef402e8bdf296a02d45a29145172626043be828a93032ef402e8bdf1d1e302a4bbc935177a01745ef8b61025202d45a28c03237e23f4a5a897722a6177a4bbcbbd16c202d45a2804500ba2f7c0948bf918062704764925713f2372c8df88fd296a0e8419e8b25153e168c4bb8c0b07023a1cab589fd10764a148028cc90c8a1c943ac94ad014629224bbcb61042a02d45a283a1067a2ef4022805d02521c7c3be885d162e08ec13e896d187e37a4198956a91fb305c0228bf91822162c4408f31027e23f44e091110a26144460584ad09b21c7c55b8d1491fb1ed410a8a050e5d1f4e5b0812917f22ef402e80b5168a1f4c60148078f1a3e2a3e9c889042a0e840228bdf1e8e168c7a9896f1376288413e823b0d2630442c587b522223b742888c0b0fd2329a349d0412a4a3a1c60540b58d2602d430983cd15cd1356265892e84eb16942e985d101ca30ec87240b5825202d434981530c2601748df8c172ad60f4c13a95530e3e3cc42d1875f19ae0ce429687070fa619c47ee90eb15b60adc407881109aa4f3400147d38b461c7c4c047078fbe56447ee4275816a1a4c0a98c11237e04a45c98b7b16c20e5402e956b079a2ef43098bf917be35cc60580e3048e138c13a8719125e132c2ea874d017e081455783470f5642bc4c4469380ba04a423688eb100e1a4a05ac05d025202d423688eb0e0d11b65e78bdf177a2fe4608858b08da38e47748c03193a2fb2383cbdf177a2fe409e924d182e33744e68d1f100e1be660583fd25011a4e09e8c1707fa3caa2e3c4ad23ad02d6309812925fa02d438f8f310b4627b41ddd0052ad502d68c488eb1822184c97e8d4f02522fe45de805d17be302c3c680b504eb168c95a913d1e6d02d638c8613077604a4802956b01ce171a02ec04f0252017430680b5179e168437c918902be353c6bc83bb1eda3e1c08991c304ea06ec6fc857309f2293c36b88eb1b4e006ca3286930f1a1f4c8ec46f980ba1be48ed8c168df3017405a8bcf0b421be4440813f0e1e3caa37cc04f00ba02d45e7870716f62d845c983950b4204a490c86f929c236646d646f98252013c02e80b5179e1c1cab58b6116f60e544448bcf0b4218346d48d99078e1c6449784cb288e427c38a859e816b16d405a846d982e050e7a382b901bd02d68ed805d977a04a45fc8b61168a01745e78143027a3ba44708c11016a37542c58c030d6a320c69491e4828755dc02e8c17057216c202ec05d0b42181467783b52a4a23846bf8c1702861c7c802957682871e3438c900501bf220409f405d8b4218145a28bbd16c22e4c1cd814308da136406f8c0b048e01742ea909f01d61af437c87832b411be65b0804502522fe4608858b01c614443a689c3040a25da06fc1430e5218146b983c101bd01760a184cb0b4224bc02e95d9027d11b60a185a10c0a04a45fc8bbd168a2d848fc85fd0d2a07146f990610baa1914256846d1822162c37c446d8b4218142fe91f9038a37cc2ea84cd2e5a567c58341438b421814236814323f217f40e28df329a5050e2368b61168a2e4c1cd8bbd008a04a40a188fd27821a143388f30940f18148208b1f01d523f626c85a10c0a)) (q (ReplayFast.packedGroup 6 0x79c81d83230fba32e4b598855063a070c37f804f1ba200640a742138046397401682770e2e0124ab58357164e084c0b391e28427008c0168c1510ca28bc6ec956b16f608141188343066e0fe410943579fba19d481d87dd081632e426591c105a605d419c83f486a71c5c011877b06a619cc7ee86750cd221241158cb903e50d4e011877b0e2e512c1a983570abf07cca2e853b84561f4a1abc353004603121a9c77b00464684ac389d908d909563c3904c83fb12d46c9874e8093059c011804916f6095438c97ab045631747ee8c17053e30544d381fd0e8d0a7e01182b92c9109560168b6107463052024c3930046012498e8357045e08b462e945d005a2d840f98c15073a0e9c13b829f0a762e4c5a290eb06a615443a3871704a90d5ea4b836921d65eaa024c3930046157c60a802d0f0e21d471e87010b96012438b83571355157e0cf802310be157c113822f045a3174037945d16c215542a881f3074e09dc5a287c10e8d157e1c9855f06c221643e9455f90be43acbd58717209a1d3c2a892308a77008c918829f87260d8c1b48329045a2e4c1ce8b6083fb15449f5885f0726008c19e83a50746549c5a28b611faa2f3c7ee84cb0b9e172433a866904560c7c07081f3053e1f7465c81fd142a59141c58471287912d629d8673096914ee9f5853598ba1f948e080230cda5eaca258a3905be13063a5956a896b1c6c6e842778eee4132138c17318ad084e7868ad7000611044518af68413160c34c86e6839b216c96f8dc081ef2f3c60a872901eb1ad48014057a42e03dc4364025982207cc5fc8025258e05fc02b8c15182221845178dd30e5a12b43978a3713f228d48068b2515ca208441282ed01ea19140c3864d0cb21bb45f68bcf0d2a54540e68b7b1d820854303831117be25ec3518562839b107c88c40f590c228d4806882510420bb402b8a2f1ba61cbc1028a3713f2349c5928ae50dde1b9c0e881cd0aba2d1403d897f0622291c5bd841f077e51ec1b44025982230544308a2f1ba61cbc102872d146e27e45168c3f146a40345fc8b25153e2b9401280590a6214ec25a853523ba0d2437788210aba06ac17689bd1fea01ec4bf8311148e08241d3827116f623eca7b8b9301ea0dd2012cc15182221845178dd30e5e28d48068bf9164a2a7c0128215258e1fd2012cc11182a21845178dd30e5e1cb40f98bf916f609dc01284b117790096102841f11222e4c2da8861145a30fc51a900d164a2a7c572855f07260ef41df8b61168a084c012891d01ea26bc1ba84c104e2162c410455f840a107c4488b930b6a2c9454f8ae506d202fc073855f168a24744d784c10b161fd401280f51b99224619494f48abf107c10282c3042640245b083bd1ce20da213bcc1510c228bc6e990a70e5907ce60a8c1117f22c9454f8c1703e61ed48238a2f1ba6349c13b8bcf04c61a04778888113960b2c2dd966d275109de60881f3208e28d48068a2f1b0a374c60b87b5182a2fe45928a9f177a162c13b8b7b083a52a45238ecb0fe909de60b8c1103e61ed48238a35201a30545de8bf91db628bc51b8dcb1ba6157c6088c170f6a52a43968ecb095a12c4a3c8b452c9208145928ae508120cac670836707260ef41d480bf16c22e4c13b8dcd026a03d40e880248abf305c60881f30f6a411c51a900d182a2ef47318bf91db60bb42c58a2f1b0a21fc5f685a3146e27e46e58a2d187e374c5728bdf29521cb42568c470c8a3d7444986ef098a15743518d80898b08145ef90db08120cac670836707260ef41d480bf16c22e4c6f480fd1d8d1076201865d11250b1e21f95f30a4a59820fdcd27252d07ce0f98c17111a30440f98c1703f612b460a8c030e321ecc7a397ab058e4f7c5e742c7840a305c0f98bf9182230545de8861145e3d1c60181fb27d628d4719858b095a144c51b89f912e6376469387190f7a1eec3d98b25153e132c26684c5083a2454625865d058d1316102804516c24d0c115822116f601bc1d28ccd184a040c5d495ad1725107660a8b45008e09bc20e8b7b2ad63094b4d8b92883b1c641df8fb515be10749b041fb97f230545de8861146a38cc2c58c030e32305c3de87bb0f662c9454f855f0c8a224489e82630cae19746ca85a3123a1d1c3a69395135e41344d38205098a07ec5b08b93008a30945a280e716f5157e5fc8c15177a218451b89f9146a38cc4b98a2f1a4e162c60182c79eba1bbc34a8719182e436c7a382c70abe2f3c91197ab05be0896112874a8abf06ac5928a9f15ca16ec05f8183120625640e980cd02562dec2888409295e0d9c2af8b61040a1a4489f42ff914607220f9cc171e56300c0f9816705fe30546088bf9164a2b945de858b1eba1c6443088210e8e28d451b904d134e40344fc875116c2398c2ae86ef061a06ac3fc41f383e62ef2478d2870da618ea410c8611a2220b20f9cc0304c644f45fc88f1182a218451a900d1cc61fa438c81f302ce5bb20f9cc11182a300c32281671b2a07ca17fc8f1182a30445fc8821227a098c26584cd177a218451a900d1cc61c643f481f390c228d48068edb061628dc4fc85a30c8a059cbd587ab276607cc16982ff00de39a40818e790d2a36d40e593dd2aed20862568c151042400c5e74821982e304460a8e35148a1c645fc887f17da059c44983f921b6288c26584cd0672) (q (ReplayFast.packedGroup 6 0x305c6088bbd0c2601345a285b51ca6181473a82a7054a2e4c10281f1047603f4078830516f60e5c1ba8991132e376444089f9068e2ea425a80bf00324e548178a8a860b08e41c083fe84730ffc309804d005a0f2c11c88eb064a352c6388305190908e61ff85b51ca62ef460584e30c2601345a28bf9005a09bc54f8b251822162c8df8c1709862e4c11c8b7b2a42300c3da8f310032142434a969f1e6a276c4ef865b0cba374c80687f51b7114262d189e90c763ed4292818e89870ffc8df8c171e62006441d964887ff00b411e8ee911c240a43448255a2e22ea211ccc0b168a2e4c2da86051ca62ef426089f1130626e411c8b93040a138c5a2839717f20cf401682551822130c2c591bf0a12305c256834507f20ffc5d484b50032168c9ca927f09f3190419384eb8a5a0ce225acbf917da44f41c24239972608e42da8e53096a2ef211ccb93168a0e5c1fe8238896b176c6058b45072e00b41e584e30c3213044c189b9068e0d0c1fc84c311d60c9463884b50911130e05f8bf91822162c2848511095a04ac2758019272913062718d1f1d6512d61838c8488db383c3ee961888c7589c78743bb864a23bc247435791b63c6c1dd431b8d76236c18d835688a3236c40682248777236c11291bd102d0d5e46d8afb237a000a0aec8d702ba180c419936886a745e4078415d91ae0572191c8d710161bca18ec7790e2e3c44197913519610b7e45f905f1026446a14fc857192d0956378878907960c943098f50844b3c6c41f42198f6a2082109c6a11609082e38c97aa83fb342cb7b41ef946a38cc92041df87460e641d28aed15ea2ba41928449091d073e38f85e2829f008c564414591ce415a08ec027235a130a07bc3291256118c8d8408590c228bc6938c6520064a5c9ce40498046002460180190c8a01240118c0b04de3044a2e866d0cd2305c011800918061ed45e782c3003230543228a9f15ca1884a228861295228bc51a90db1ba6349c6c2896719160adcb2985bb112612b47c096c707f206245bd8e11043207ac0ba404983e619cc07b40198012008c0168049023a006430985a30ce6304460188491816305c3da80850b8a1cb42568f4d1fba3e0433d92832aed0216011800918060124608811d0032184c3398c170f6a19a45fc8fdd0b46288cb2482b725062ef476e87e92d0e3f7c33d4019804601246088009180604743398c170f6a19a45fc8fdd058600b400c8b9304de19145728621288a2d140428c0b028a2f7c5de858b1412138c3f787ed1e6a1a8c492897b06223b6c51189dd1d650516011864500120064024811d1fba19c433480851822302c5fc8605177a4f0c290858b0d2a1b0c97886e709f227d47a68f80810b008c016871f023a168c42e87810ce6305c7ee83cb063e013415392d905c2021208ec0231dd208f2024c02304ed0066011802d00321e041fe8673182e19c4b4d964880330064011802d077200241fe82b91b461c7c73b825f18c246bc38088390ee60f6427983352b163a7430c4019804619cc338969b2aed002601180090032305c0a28049005a51c438c81670e8e172414f40498032008c60a8c1700120124322811d03e621945178d2721b60cc438c8ad71e1a506c228817315ee3e4c34a86270c5243a4402911b179e2f7ca6d8e7f18be12b405f84d9095602f208ec023003255dc00483310cde517491c82b70c6214ac08e83f6828b008c00c8c17001205143bc877703e6517433781672c920cc491c82b716660cfc318800308a20fda00cc009004619b462e84b52a3a0c0c00c81450e2e3b343bd83ba803312d47538c5c8013008c5c98019181605140048c170cda19cc62e8679096a54740fe853507fa08bc11588590e3630545b092632ad610ac0ba934c828b008c82682550059002638c8009003205140a783fd0a763f720a7c0231112157a0a2c023111200b40f9945d02ce5eac8e0808585be1d2cb244009804600640248085182a00245bd97af28ba073a004c023003202140048c14810b008c016808507f9002619e8023028a00245e7808506ae55aa004c023028a2fe45c988890032302c02487290c8a2a7c5728621288a16d4440886524122ea45178a35145a28dc69381fb1a3e27e40b38ad71e1a000c0d2844115ee1a5431488050dce1bac42787af17be536c9ea81230552341474792db00124594616820b03dd0516011945d0cd623bc19187dd109a215450087052c92077caa58002810b3f7433a893880331c5c0118019029e0894109802d0f0e09dc042814508d9089625a96d68427008c60a814f0e2e012460b81f30eee5ebc0e7cfdd10ca28bc69381670e8e12b4a6d414f8e2e517411787d28033073c3bb814f0046073c13b8b7b00322d14024864504262f3c066822484ef276401642259cfe3052109c1cf0eee1c5c7ee8675197208ac10941cf804600645a28b7b044a073c3398fdd03e600b43c383cb009a32f20e7c02316f600645a282250e2e073c62e8679096a364c2108ee92a3a40ec4d384c0839f008c0e781f2844b012432280230cd2089460a802d11da363a112c0231e862f3a0a7d45d11de0c8c3ee93d88033008c1a9802d0e2e00640a781f32ad6317433c84b51b261084a8e874a829f008ca2e866d182e59242058167044a5eaa00cc02306a600b438b827704265174334866f11de) (ReplayFast.packedGroup 6 0x21acb02802d05ce084a262cc7f11422c0432296988987237c34144b5812e026497d44a386562be457e80930132144426c86fd07ff221401641c383860cac1b2caf9083e07764408b20838708143be8b1903ba04ee57e820502761c7c04b8093012a026405f81c32482144425e872b09b22c043ba81530fd22ba44148d0f0269070e05f8093012a26ec4e18d27126e04d457480e724262c0209dc093012a02641948ee1290a0ebc66a81c306ca03cc16b84d90a22270c49b813315d204ec83e8cee878f218c51a8973016e217c1378097012609fc11d8867146a38cc3c9871f012602643fd8381a4da1dd2173c71f09e61dd42fc94110bf902de05b877716321de458e871f012e024c1738af10746219c51a900d12e609fc11d83059c3e4aca173c77915fa1ddc1828779163a0e9c1738ae8860b2c6458e871f012e024c04c8867146a40344b98e332422144c10284ad21421d32173c0b70ef22c741c9839d15ea0ca485c8ea905ae1d941328267058e000c1b28363045e102491882c10a3e1eb216bc71f27cd0b1e38f876504ca099c06c80030a521ea205bcafd0ef22c743bb871f09b21d9c16382d715e20b9c26c8c91054e128c1d3839d016e2ba467e8af4858f1d9c3b184d915fa1ddc3bc8b1d0e3e0b5c57882e7058e1364049809906522bd41ce82a285cf2c7419682e685af136458e871f07460b5a173c2e715e20e8c15342e78126026411385111c6628d44338393074e0e7498e90b915d22bd407397ab0da90b5e58c8b1d012e024c04c8867146a40344b98e33105a484428687b3240d0b1e42e8dc1094613dc2b68ab30f990a9e04980990547219c685851084ef350c7ba4271840a52a2131c1d7034508e6b4696170b0d073e7da818e831b0efc2b440498a56063490d80028023222486d8f47039e0a8c0088255067209c439e823904ee5172008c88921b6073c1518f4704c600b460a87b302ce300c00883370e4e0afc02488611de228d41028c8b040608ec1538c550fd22bac407875718150a9e11d90cd1932026c31c8dbf19662afc6054049805a30540b38c030a0a0a9c866843d087e2e4ca0d852b29f636fc6598c0b00921fa416342a7857e1c9c3d990eb18aa53ec5758f8f2a2100464448f4702ce436c0e782a30a0a3d84008840b194a0f8ca338174802322247b0802d1e8e059c60190db039e0a8c28287b304c6004415382d706620caca9f8a2f1ba61ad439642d785ae53349b682bd087e0fba16bc52d005a305403696872bca5a6c3f4843f11762e4ca0d863b101e012460582c79e962d82153c33902ea0fd416b8ca485473d1c337816d081a32647b084f884ef102c3a542638d6e369212ac7250a5a3654ac8945c839f00445e78889244a3d1c86d802d182a2fe40f98263039e095407a42718a4a063489d806f058e09c4519874a84ab00247868ad71b2a08e4a0d83390a4a1104b3041cf805a305454f8ae5164a1ecc0b38505180605fc77890030d0212fc1658405041e0212008c8891e8e436c01685a301de00440f985050cea05b420684f8802300b460a886121b622247a386930b4619a4a7d8003087e0af417386dd039e2d845de802d182a03bc0b38c030f6616d454f8ae5164a28bc51a8a371ba636146ec900d1b961cbc3968ecb040a12b41058b7b00222d1412a8c112cb614140b694ea802319a42d1801084ab21fc1d289bf011e198c62587f5112616042838341185204c40d3813484170ef467041cf805a30544448f4721b603bc0b38c030f66168c5238b7b2b7610241958b45074e21a47788a2f145a28dc1028dd3187e372c1b3872d098a03a4256850503e619a499540ef81de1c943938175031a08e47b18fdd22761d2a0c6c7250e4e05d442c87a70a4a44ec1fa40ef81de0b1c0c685250a5644ec1388002831b1cf438340ef86720cdc2968706805b063447680ef005a42b41e5802c81df00b41e5802d04161e040c681cf01de3044474906d1fa1073e46f887481df073c0778b7a839f0634016820b0f02186a077c0ef179e305c60187b504aa2d14026818d005a082c0e78b930f021ad41cb80cd0b7a27344e98c3f190e23b439a8873040a18241518bdf04763f6212ac02d04161e048d0818c841703bc105813d0479082e5de80ef179e0ff45f68c03031a30441058c17003a0952105c651270d03be077854d031903be0c68277180603bc016818d0cd2082c110822b0d8909de0c697490b4619a43078729251a53ecad892872a1201945ef8cc70f6608e639e87de831b00b411c818d07fe09dc608823917f200b460582a717be0c146018787078e1c643a48747177a088411584ad09961334078806f20161d0c71985d313ee002480484b4860b0ffc8df8f3104ee304460b87b518160a9c5ef83ff04722fe400c85a30ba212b43968a051382402c5de42a787fe09dc608823917f200b463185a125aa1e1c60b8c03177a1ed415380190ba234c47b287e90a4d0a9e01683ff25aa3d1a13bc02d0de208e611c83ff04ee0e045bd4277854e0c2c11c802d07961e04a048c1707fe09dc6088bbd0c2601345a285b51ca618145fc833d060a300c4db87b51db608ec12f8a231726264c07e839706e90c16153823907fe1c7c01683cb0f0250243028305105e1d24265828323390c160b38f30854f08e41ff82770e3e00b41e587812812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10458e807100e6014c03a805100aa02dc4be80970126025404c8867146a28dc4b989f904fe1ba412386951f9a2bd2054c18b16420b6c58c8b25119601c4039805300ea014402a80b712fa010458e826f0126238c0548a9d15e22bd48ac84a9048e08546ae418b80822c7443082db16322c940208b1d145a347c0c58af10a0e0e741d38af515d237fc46c81131c9a03cc9da8b048a0f062c5788a3512e62c94038807300a601d40288055016e25f404b809304fe08ec123806115e90c060798c68831728d44b982db16322c940208b1d012e024c1d18881031609fc57c8af50476114c198839111b245b491442db80822c741808b21288a2c9416d8b0d0987192c1fecf5b0a810b6e40e8041163a09bc46d83fd073a0e9c57a82db15d10ff60208b1d00e201cc029807500a2015405b897d012e024c4318a35049e25cc261430194f22c940208b1d012e026458688cf06022bc41d18863146a40344b9882b03161fa4a028af48603233c04b809918ee107c322889f0a821ecc55240418082141c5924041878e2c844708301160202dc1fe8b0915fa04f4137899b00822c34578864726ce37545884507816e0c041fe84f991062c22180c3c716420c04276ca7916190c061e38b21060213167748b0886032bf4038807300a601d40288055016e25f41e38b21027a2c641378301098a2ba4a108b050c0a211a262c61302a623846f0430195e2131457483a10601131657e807100e6014c03a805100aa02dc4be84c5160a493cb7b44c5878e476c590430195fa01c4039805300ea014402a80b712fa0f1c590813d1632024c04a8ae928422c1430280eb06024c1c4e180f327d1130e13f824715e912d6454887f28890c069208b232ded07de0668e54831701c4039805300ea014402a80b712fa025c04983950315070e1d1839d15e20ca457a412596121a6c59240bb8726107c1b040b781762c8405b81f7024a2c74049809910c228d48068e3324da070a163c09701321fa43fd882b1631070e38f8e470eda070c58c4219812e026410c427b961a218451b89f92c0a150434a86450c96195c5848b010b4627a427f4125812e02641e08d6f2706186c43c8b19024a27d44fb8f39201a20b43d987b5162220bc2569240824b2c3459296050a821a840928b04846b03f409941f781762c8404b807500e601c402a80510132014c11a8b1903ee12a43da882d01762c84578805300aa01c4039807500a207dc2548215016e1c7c04b8093144625c444092dd04f62be41c9839504762bd428e8a4f2f4907de0fb80bb164202dc38f874902ce21fc584423583ee08d48f08b10846b12d41638af1016e1c7c1378b17060207e413480bb164202dc58b823b046a220457c833112e628d438f843d285a463c58e875f076a23ac6d38929143512d616382d5016e2c5c1bf84b50eba2c9225ac0bb06b721f459042c78ff602ec590871f06b60b1c4408af9081a31521adc0b701762c8472384ed09420ce4175c88115f10b1e05b87fb01762c8438f888115f20fd427687ab0a0a05b42784235842a025c049827a83ef2bc41378205155e0b1c11a922f03ea07c405d8b21016e1c7c0fb8b1d0ede147440880651102120457c42c795e209bc55782c7040a02ec59080b70e3e07dc58e91b50ede203416bc87d00590b1e3a280bb16421c7c1638023002231243d782d70b4654da16bc05d02c10b1e38f87ab0f5e203c8314161910a2be205dc0b70e3e02ec588921f0f9e23d41028747095a238458e816115e207de1d188631a1248420b0c41f24e619142129003160104ee90f8a390f9e1d1cbb785452a6e4024b3340bb816e04ec58e9409237e29e4774863507260f345808b0d16122bc405d8ae8827704ec58c872904de025c04c816103ee218c51a900d12e620b461e87b319a107de1d3839d07462ba457a8af119fe107c4b241618e521c7c13788e703ee0e4c1d3839d07462ba457a8af119fe0ca4a86841f1876446442e80e706c20584069868b0a8e1eba0fbc8e7161a04ec58c872904de025c04c8863146a28dc806897313f220b461e87b3083e22943228540827702dc472871f0ff61f243d4884b0a86350479f40b7894602dc58e8a7903ed02de251813b072602dc38f826f074e0e741d18ae915ea2bc420f950d1f3a0ca41b08c3b1d52034c16382d70ec63e6a0fbc4a302760e4c05b871f0efa12d4578849709862bd4194885d098a519c17585a302c207dc1ad870b1876225c2c644c5883e46fc75b88e12a1a41740cf90a8898709bc1cd8ae91f3a30ec75b44b595fa2c34251813b00a60154038807300ea014405b84a901320e541d08af515d2057c8df8ee9160a2c0464e8b0889472c841e3c87f10fa5112182c87d164904ee1e38b1d15fa1df458c805300aa01c4039807500a202dc254826f027630f44ba89711382288c92084bd160212d48df8b2082770f1c58e8afd0efa2c64029805500e201cc03a8051016e12a404b8093013204ec11d827f12ea25c44e08a23248212f458091bf04274bec590413b878e2c7457e877d16321c7c0498099027625d44b889c11446144426c830483871fa4959413b878e2c743be8b1900a60154038807300ea014405b84a904de48440e18213040a04ec1b3421395fa1df458c885b1f6a128c4dd8e331e7227dc51184b51642130c58684c51192) (ReplayFast.packedGroup 6 0x2c0426c85c11de6181c1808600824b02ec5824113807e09fa083c16900dd037658686972c0903560528af5007e024c04a82348177086405440a5814a2c1405d803f00822bb457e80d5162a307c26c82a681ab00fc27182a6814b010457683b1007e024c04a80a5164222044328af9146e369c2fa8dcb060102960528b0d007e219451b89f901ba041c58c40a580822bb41d880d51642044c052833105d502960208aed014a2bc401f8093012a0e2c7e780f315d204cc6e58a371d31044e21e844921b5035654e80bb81760cc457c8881164213b405d833115f200fc4338881164228dc4fc80d5160a0494a22869722f5035605d805300aa01c4039807500a212a406a811315d20cc457c80e1007e01045768093012a219c51b88811b962c84099812501e62c942e1930082273db40c540d5807e13641538afc817700fc43380d5164a02ec5868113087a0582089ca371b960d6c0528af1007e044c1b08b18822701045768093012a0eec5748135019a362458040d581762c340208aed11b6246c74f92291f9a035205dc03f10ca00fc0498095013228b451b8d1f1b9627e405d80f302662ba40898b0513fe511435086ec817702ec590804115da0ec40928dbd1649049651b8a3503de037458c4107812a02641b086ed150a2c9206ec9f9012a026447280dd15d2096c37640dd93f2372c0528af1007e024c04a8099026a1bb4066869516023f3482481248177010457683b1014a2bc401f8093012a02ec5748e99146e22046e58af9026610f48c240bb807e025404c84b510ca2c9451b89f90dda15040e18657160102960208aed00ea01cc038805500a2014c1d58329014a2bf405d84a901ee2c049b095bb06c903560ee8af88177024c0208aed07562bf40fe8a351c66026428984ad06524142052c04115da00fc049809515d20374574833d06d600fc0498071012a014457e80bb01ee176c4338a371b9604d409980d5014a24ec08342198d2e1a84a2241fd807e2192097c21f1b8103765889561017e373a05dcae9007e01045768093012a02ec9c480f31bbe04ca05bc1fd016d00fe06e8b0d00822bb404a8099025e2c6410c8b21060a233c592836115ea0e641cf8af115d2107c0ad87eb162a00fc45286451f8a21821b0c1ef1c5d09ee11682da843304bc58c80dd161a0864578839915ea130c4309445146a07be8068e3303dd086606e821910b209ea10cc04115da04bc58c80dd161a0864588822d07260d8491882191622217c0208aed09862c244d38a7a860b03745868381083e2bc41d2839915d20c1457a4381825e2c6404b8099113e1ecc41041ef83de4aca097c0dd161a04bc57883a515d20e6457a83c716422394182c0a904b701d4039807100aa014404c80530d2a3f3459286a10d36070c5828b091602044c2d48e5b0c0212a426c8afd12163ad2054c095013202a20e1c6950d424712097c0dd161a0104576812f115251140e184c31641070e46c841f0b1e40c2097c04115da0e4c06e812f15d20e7c57a81c316422c3404a809904b61914325865716122c044308a3713f21bb434a850884b703741fe8b0c83870c94a86841f11ca390c24884472845063632b83fc825f2c940b0804115da2bf403a807300e2015402880531cce56ec25480f7160103761c9804115da070c57a8399073e2bc457481e701ba0c942ee818d2462107c59083050b2a23bc097844d1d3e000c38885550b21037606e8b2510c228d4719845106365bda06ec04115da2c6403a807300e20154028805302b61fac58a8a7901ba1c7c59089ab043212a20e1c39303862ba41d28af104b60e0428ec15b16310e06477804115da0bd4592838106b5096e0208aed04b62c643f48afd0652024c03a807300e20154028809900a6218451a8e332482144425684d9158e25f4b7b84e320a212a425e8b011de6180c722818e870323bc19282db083e08a4767900703ca3804838425b80822bb419487e904b62c9448581ee84b7236c224891b1005070e0208aed03ce070c58c8861146a403471992b30fd207bc59288db0892529c40141ef8fd20104576809301321fac58a825f0e3e0e020efccf901c1070e1c981c315e2010457688ef0bba077c21e81611649070e0208aed04b60ca40e1885703fa0104576818b162207bc7d841fd9b92087c07841c380822bb412d8329016e070c0c58b1103de1d6c3e08fb083df0104576877b0175070e0208aed00ea01cc038805500a2014cab084a903172c0457e80f790c212f40f740b781ce3724114931e81533d6c376404180822c7405b80a9017707f443040a980822c740c583a715d20e7457a83a315e2070c1c980a9115202dc137892b01ee17d40f88af901764892283c3312249062e054850703160d6a283c0a900e201cc029807500a2015405b897d00822c7458c827f8fd64d14959418b80822c7452d818b15e2107c038807300a601d40288055016e25f404b809300822c7413f824715ea0ca49088205012a0d841b383ad017e373c57442db8652107ca7a418b84de0cf40c58a35146e25cc4fc8c3d11ca02a416d8b0d110a2be43f18b090d36581216dc0a9214a05820c5c041248902a659282db1632062c59088cb00822c74054839303860e8c1d38af115d2383420f9249113d02a60c58b2105b62c645928d89160251140548b0d0c8e)) (q (ReplayFast.packedGroup 6 0x2b140198035221253745548aad019a3f1a0aec999017604cc0528ac51af60e4c1da89c682b721846859278826b10241959229241a2942081c3a7073a040a099c0f70175049638d90188227218456e40f781ee04364708ae082072aa40be8ab481ef235443e8ae481bb18140cc40d58d561a5c016899b159902ee56e8037007241e2059cad9027a02a643e8ae0814b00dc01c8759142224d4968409981321d443c6409995a21e2455e8aad25c20e8410a8cc511d6491a04bc303020602f2049d08f110e2faa03ac87f0eaa2f92039cf0716dd01c615f82b702de0594291806e80bf0e441c583b723b101563e488e5113e04f440e840f174a3974443805397ce04f45f440519cca159c4294049a3da2f742148bcd275e3c9a020ca51290500fe251803f163a13140208b0500e201cc029807500a20154024897d007e2c744418b2513362c3457e8c9301b90106038807300a601d40288055007e2c740208aed0796017c592944513363a8c46a8b0d09522bf46bd8b01097a191c769924080bf0d6c0208aed007e2c741e5807500e601c402a805100a604f42f692d51dd234d458c84a916022c243048afd08fe2c32024c04906b60104576803f163a1e04a04804115da00fc1e58b1c80932c9401f8b1d00823644576403f80922c6401f805300aa01c4039807500a2218c5168c3f016608ec0528af5012625f46d087e9012e2be402f8371164a10acadb409780922c643ae8b2506b602562078f3e8127012458c803f10c628b461f80b30476029457a803f01262be402f8371164a10ac46c8d8a81270104576877f064a1f2c72387fb0e3e02cc12c825d09ae44ec0378093161a02ec58285e727320ce40b4844103ae34fc17f409391de07944298cf502c1012601f805300aa01c4039807500a201242548863146e27e45168c3f146a322c80680970132056c41687e90f661ed45908093162a025459280a9116229e4b0240a9807e029457a80b304760dc204ac0b300822bb412e823b014a2bd401f8f7d016622fc46388cd142e0494586409382b61fa4059823b014a1d446fb8b252d6e1eac393974b18e9012605980a5007e012458c8093012a1c644318a35201a4acc3f496b70f55025601f804115da1c5c0498863146a38cc3bd94432481024e3d980491632025c04c8820809301240208aed0f0a02cc19288ef012a2c940498aef283a2bac22683228127012404a8b2501262c041a980b30476029457a803f0fba11b47b38ae902ba2c1406a80fd1d710256024809316020104576878511de0c94701835b0fb235046574093807e2194024804115da1e14059823b014a2bd401f8093012a28b451b8c3f1b960c944778e030152017c57c8e6722762bc4b4496ab15d102a60249445153a21fc5904049961a03dc46c88e5164a2c840c68b0101763bcc059823b014a2bd401f8095013221940548a2d146e1a5434d8c3f13f22c24377864500be2be473c810d02e618ec707804881ef1f1c07b410d82da39e207bcb0d00822bb419280f70f0a285207bc0bb160a01045768785016608ec0528af5007e1f6c84b8dc710aa152c3a7822110ca02a46e0826d145a1a543b58c3f1f6d02ce01f804115da025c03a807300e20154028809900a602cc586811301ee04343bf877b163212a44318a35201a0514109410d83fa28d4719811303162c140598b0d02662ba4305804115da043426c841101ee3bcc57e8093013214342568177026a1dba0bbc7230cf504d651a900d058e044a07bc11315fa00fc0208aed0126026458080f710ca2c4451a8d87139104ce0898afd007e01045768093012a02640998b01026a2192099c18b160a02cc586803f01260254779860303fa28dc6e5813301e605da09ac0f7146a28dc5888e331b96272409a84d9019a142ca468af082ef35842fd81ef164905862c98002822701c4039805300ea014402a897d02c202cc5868113163208d459281dd183205da11ac113163202cc586887d110a28648528b208433258445941ef8d6213e20eec03f10d228d47199241095a2bf404c80930a22136451b8dcb03162c140598b0d014a2bd40208aed012a177419288ef15d2013409a82a1054a02fc10283bd15e2309406683f91602123430185c10dea17620b0c07100e6014c03a805100aa25f40898b19007e21a451a8e33146e372c0c58b0501662c3442f804115da413458487850952058435d88831649044e0c58b0501662c34089831b1649062e57e803f00ea01cc038805500a2014c2ed818b12fa33c4b50418b95fa00fc049809903160a8a0e1c8570861062e0c5885700822bb426c87750ee61fa43bf851c83172bf42ed80b3161a00fc0208aed012601d4039807100aa014404c8053038612a40c58865146a28dc7198dcb24825bdc28880d5095a1364574861103ba1dfc58c8c6b02b5077674687730e4219ea0e1cafd007e024c04c8865146a38cc288804115da136427189c9162902ce05d8afd007e024c04c8865146a38cc93780a90d2a00fc4328a351c6628dc6e581611622026404a89f90dde1914582885f00822bb403a807300e201540288053139225f492084ad03862c04323865716125114590904d0b52044c31e86011632188c05987d92ef1070e582803f012602542e08ef30c0e175ca128ae882c32c1457e803f0126025404c80f70a22) (q (ReplayFast.packedGroup 6 0x2ae47338ab080ff029456e8c6d00822b940528add01322b5403f839d074e0e8c55a8aa9156211644418ac880ff029456e8863158228dc6e5807f156a035455880dd15523e3455c8041110a2b9206ec033006a4c0a06ac04115ca03544428ab881ab01fc55a8033006e28d44b9827d040a026456a840906520ea42fa8507082610f41b4838b04ca504c08b407f806e28b461f80dc8083029456e8037006a0104556807f156a0e744af407f957a03545628041155a01fc5588103158204340528add01322b5401b803301ee219c6ae8acd145e08140898d2715b216e464184ad27f62b42081c0a515ba112408140f780fe2ac41948ac101aa2b140868041155a029456e809915aa00dc0198867145e35746938d85040a16e42dd84ad097a02fc56887170e9a2a541b387b315762b8203fc041155a035456280a515ba026456a83a300fe18cc4e3407f80822ab40528add0746355a020c041159a01fc56080231592191c0528add01ee2ac406a8ac501322b547458aa908c22ad41cc88671882271a089c0a502b62b7203fc0a515ba026456a877f02b62b62020cac1014a2b7404c8ad5006600e455e80410ef62b4425e8e3080832b0404c8ad501aa2b1407b8ab1022613cc02088571b820964650876e8083026456a811309e62af40528add00822aa41d2807e80831aec30585fb00825b4c40c825d064101fe04c8ad5006600d4066807f026212f44a38ad1187e1c5c4e38ed708b635aa089c0a515ba026456a86bb157a00cc01a8a7d0bf2182c55483a5019a01fc09884bd128e2b4461f8c1f138d03de56080d5158a04340198039157a03dc83385b8821b008c564809915aa19143238651159a2b8435d88cd18a622744918ded2cf2000c2a781b90e2103de04c8ad5095a12f46958ad081ab176c74a8935146e02ee08980a5814a2af2059c035007217944ff86a1026502960528ac501aa2b940598035007202ec56686a1254d02ee05d80f725fe2aa207bc0d515ca02ec0528ac501322b5401980350072048c07b86ab0d422b2456697492296183c25680bf0a1e270c49b8131021a0e4c13940f7814a2b140598035007217944ef8e3301ee2ac408692791599043655080ba81ef00e40528ac5017600dc8898ab501ee0d7c56640f78072029456280350bca277c71992790165035605980a5158a00d401c802313362b2456680d5254d02ce04c8ad515b204f457080b315ca1b844408ab881770294562803300722b0408680bb15520f3407b4133829e2b9207bc09915aa1de4a048d69047902ee052809915aa048c07b8393017635cc8108ffa81772b4456084bd014a2b140198039017503de0528ac5158200cc01c80f7021b2b4425e80bb8a1e02ec4dc40f782462b040528ac501322b543bc80f715620f0430d937281ef00cc01a80cd0262251c05dcd1f25a1029604c8ad501ee363c05d8aa901322b5407b8abd014a2b44556810d0c1218145668ac10dca2ac49c18ad92db215e43658ac8821b03dc55e80a515a202ec5548ddb15620e84970896f1ba6043455a83b51af640fc560410d814a02ec55483a125c225b461f803701bb00d41ba40bb81322b5407b80a515a200dc019803502be18347b78ab5156203745568395017503763c09784817708546b840a5814a0ed4052839301322b543bc8717006e00cc05d8ae1027a17bc4568ad9155a17dc56680dd1aea32dc102927914a609f206ec10d017703745648ab5014a0e4c04c8ad50ef200ec57289c7132e27e405d887311d62b644768acd052e2af206ec0a50782026456a87790e2e0d3c5708881027e1d7c15c8339066e037413b40bb814a0e4c04c8ad50ef200dc01980350c0a18344378ac115524fd40668d6d1561029604c8ad50ef200dc01a8d731afe182456680a51592008c15c8ae5157202ec558938315b204cc55a8d2d254a2652099c09915aa1de46bf80a515920ae42d4871713ad02ee04c8ad50ef235fc0528ac9057216a46cb8aa915821c5c06680bb13ae2ad205dc037006600d41cb93f4814b026456a87791afe2b046b98609159a191c6cb8aa9006e00cc0528ab5017626ec4e18d27121e46942dc8ab1095a34ac72f8aad040a0e6c13e40bb959a026456a8abd0ef200cc01c850f24f212b494e8ad8814b026456a8d730c122b3455e8ffb0ef21c5c0198039131a02942879279095a2b644179383106246d442040a581322b543bc8d7f158235cc3048acd0c8e18846cb8aa91376349c8d285bb156202fc6b783291c9216c45704099817604cc0528ac52cb2282c5098dd3121e05740b08177155a026497083a110f62aa20bbd65902ba2b4450989991422270405d817d02ee2af20bec3930772271a0bbc0a5158a02ec0998033007205da0b0d65902ba2b4450889c1014a2b1405d8133006600e45588161078a2af40bbcd7b245a2b020b0c0bb156259640ae8ad11416374c5098133014a2b143a88aad02c22ad41d781771af608145608cc51579058609980a5158a02ec7b78aa9133200dc01a954282bb284c4cc890f014a2b1405d81330ea200dc019803502ba2ac477a8aad02c209f410289a902ef3dbc1d78d7b1201058609980a5158a02ec7b78aa91dea2ab41c9839b10ea21dc55a87830bd1057650989991422372c05d813302ba2b040b08ab5138e0e4c1ca90ad1559058605d8133014a) (ReplayFast.packedGroup 6 0xb3c3c08be500a62f041038baf13b21b741e58d7b17a202c458542cf9b1a081e103887d11aa00b2103c8e117d502c60718be317c22f9c771802d09c61ed479a82071d5d014e2af802d01c62f8c0588baf097a014c5f5856117a216e44e68d1f110204fc16792288ac3157c2b342cf9b221a54167455f80a63c92058c0b111d62f9a058c05317d6157c5f080e317c61ed4a1b8bae80a723840588b37175e217c029855f17c2038c5f185ad22162f947b58bd08abf02c459b861509fe237c48644ff93360ffe1ed802c81630ffc5b683c509fe2fac0588be111be35da058c3ff16da13fc5f580b107fe2db427f8beb10be014c0718be317ca2ebc2b0802d0fd6157c9a045619b0615844fa84ff17d6217c95880528acf00ec016456189fe2fac0718be307fe2db42e28baf097a1cb42afc7b31d6d13fe5d784ff13b22f9a27fc0e3270e2f8a1ffc0e317c603345d78feb13a6321c4ec8be707fe28fc5f543ff8796048c2da885f11c234d453c861906ca00ec1ff813e8973128425c449791022faa0ecc7190b421de4648892f288e132c2cf819f24ba2412071c0e311c2076218ec71d0e2e13fa071cc9f16a6125c4cd8baf063a2f942af871901c600ec5e884e305be2e1412385610ac749a43d4856f0da5158634a87e901f10b7e01d8f1b1336112416f455f865e125a18ec31d092f217c016849704c22faa25cc4ef2c65125e54e815706cb2fa4a208e7b0aaa12e421e8b85092e103c09e8365237e25943eb868903363c241e688aa86cb39ac1b2454fa17a0ce20c0c32b0301153604680890da5152e46788a1113e25942a5844321621e6445f454b80462fa44438ba48a8715bc2b9862c8187233c0614427833e109c1b145419a82535229dc3cb1d4514d699b93068a4f038408b94168a3b4b5c983450d8aa24bc429044d791c2460426b450ba79a1b5a1e1c0e7201222641e1450981e2175a27fc71b2c8a37e227cc06d1fc913b62f98f8489c350d434285d289af388470682dd201113163d9843089870ca461a43c38786521a033c45300ce37d225ac8952c3630ea172c8a505ca4022254c67311e1128e38f90048387070ca3644819a8249ca23fc0f109fd070e07885a104ca070a236c0f108c30964746430585e60c1222ecbbb17ba55a45338d7d2511116e38c8e3e88b303940d14439838a36ea218c7270f5d10be5ee860317ed104604683b1149e341a108c211080230920a0c141027217521fec44107fa05cc2d1852d250e3d8c7ee8405856e53aa1fec17307fa0ce4aca844126990ff619c85a3038e0714498928702e60fc49a685251f261b8c03743c7abe2354a1ddc30302ea19021dbcbf517b6535c34b802317d10ebe8ac8b5d2e1a2e3a1d5c5a3064d0e0686b82350ea90b3e1678be486cb46ac3c38dd486271a148048d410fca227a042c313127d00fe0ed815c806700cc01f808480af00fc02b4361807e45921adc03f0fe90d56019803f13090d4e01f80330d210d3e019803f08710cb6019803f14d10c8e01f92c2864300fc0198faa863700cc01f84e0814300fc0504305807e00cc3fc421d807e0872180c03f0066385217fc03f2d850be6019803f1b85027601f803301390bae019803f0dbd0b1e019803f144d042601f8108854f00fca6242a3807e5c6a150c03f10d90a5e01f90ca84ff00fc3e14277807e1f12139c033007e1cca12ec03f0809096e01f80330ac108d601f8a5c844b00cc01f8968842700fc8ea41fd806600fc90541ef806626f20f2c033255d077601988f683b700cc47941d7806600fc61441b9806600fc7fa418d807e00cc492418b806600fc48f407b806600fc03d417d807e240a0bbc03f1241058601f891c82bf00fc625415d807e24620adc033007e409a0a8c03f1929053e01f8c2c8267200480d413188121202089c73d0a8e106a086c1c11f2d040e3228f5c81ef1ec42b78ddc804b009460140dd865a089c25240d581aa2e945be8ba917422e8c5a587eb2b7d035606a8869145e374c442872d180503566068c0716ba30545c787eb048e10bc7a740bb817641ec50740bb8f6215bc36b8ddd0112006c13440b38e061172049c09313c102a60ed811102a101fe46c8c2b00fd00de50d85fc8027107c7848037002502960c189b28133107c88c92731f39010673f8bcc8073191c73f403583ce3ed41df8039044a05442b58355006900e682991bd1ef100de24882dd1e1100d646d91bd09220be42454033814a2b7401a803917a6010401b8113159a02a40198603103a026456a88db1ac21aec6ad93171186112c001404195b2029456e8035007201045e940a98066168404c8ad50d7227aa020c041159a02a401bc03715c902a601985a101322b5436086bb13d601fe84680028083029456e809915aa21845168d1f01662b1401b8ae511b25b6201bc0a9006600dc0a28acc806f00cc6c4811315b100ce03f8aad01322b540198ad10ef600da019cac1014a2b744308a351c6600cc55e403780fe2ab404c8ad5008228b461f8d1f006e3a541d88a3c8083026456a8717014a2b7405d8aa900fe2ab474c886515620e4c1cf8040817702ec5608a351c66026456a807f155a28b468f8e95157a00cc5688c3f079228f401b4033806600e49164037956a00dc4e340419f622ad201bc07f155a010457280a515ba00dc01a8d2d0732)))) (q (q (ReplayFast.packedGroup 6 0x266c43881470ef21c5c5fb80230026066c5ee8e41236a12b40258b4323ca26e468f8a71151a2e420cdc77911aa35d20a3c7791add051638d85ab192104de195840919221af41ef412d99ae1c5c3bc8e4a824f0f046cf8c90821b064c50d403f818e033c01f4051864a1dfc028876c81ab36248df9057028a45bc054841f0182043444a87cf18761f543eb80e92a1a035404c94ed20ea0efc91581e108b2073c42d94b70bae053424d82930a6654140df84a902590356074878b0f66013406a89070486134424c849b0036169452085d3077a063c30e8127090a0a9441e826c824f068c7ed80a72252561430040d581d2452453183690bae174c7da8393077a120c25684990c3a068c06a80a72201043605480c1083e45bc6af80e281df0efc83740c1883e415c19581ad01821b6c80482b723d21afc23587411c91030619590570f9e30ec3ea914701d2063c23593f901a6431a054d16f237e066c20781ad1e3a03bc0a293351b1246fc0a2916f20ae0304077819b081e06b44308a3713f2051c322900901520adc44a8a35201a049c6458883175e2f9459b8a83026e162c3f583a512a220ac180830b17c60b94086822b0f21051e6c4814501de066c2078861146a40340d6916f0db61ecc4418146835b168c339911902da4d5427583aa824f2dd44418b6d1abe1ecc093419b81de46fc6c4859b2b9104de20786db1abe19145f08baf166e162c839412796de2d9c9198edc81df0304026916f028a46fc6c48b7b168a03bc5f68137024e1ecc3e78024824f46fc8b78c1518162ef474c8a3713f228d46458e33201a0e946c48c11028a2fe42c58a9f0db6191480486851eba082437782c3056e1a740e881270f222d8408691e51806009425d830102bb057c1394127858630546058e99146a322c5178dd91ba6304454f8541040a08ac0938c03004a0dec3db82a081df46fc8b79057028a3624826810d004a1ecc6af80ef084211ec23b94772ad503068b78145237e3624010815d018230545fc8bbd18162f7c4308a35145a38cc68f900b005212b45f6939b0b4619cc0728c3b01de5b04515415d97b206b45f940c19b1200848df80c116ee2d9c5b992332c1e2daa060cd890042048c8df80c102ba066c5d98883021a41345d7419ba37e066c5ff8883021a41345f4419b8fd63624b07859b11062f5420792bf17a105760a291bf17e2301c5da94e317f63d743e786450db60572060d1bf028a066c5478bf1180e2ed4a718bd70b1621847ae8c45145a061c68f86af01821fcc0f781a70bc103064308a35201a437416491dd0181066e0a291bf0fd6066c5dc8d39175a29dc43090dd146a28b44428c8b1a36347c6748df7122622cc0a882ef035e0d3a0cdc7eb028a46fc0cd94cf1a2e2fd20cdc7eb237e36247718bdb10c2220c51a8bd1201a19cc76e87b30db6166a0aed057237e362438c87cf021a49cc3c883f90846119423b8d41099a475c102976f04420a1c29180f10bae02fc06d9309071e1c341a54137a2de038e8b885cc8153460c5f340218b42415c8b78145237e181c25a819b0042402434286731132038c054956b2bda191490c9539172a2e7459e8f5c81c70adcac88571125a14a428585c08043415c2d084b522de051445285d30db60fe42328477017e02a401092190db102a62d0819b015222942e885d31a82131c2a280db2bde1eba054c3c90b42066c0ae916f028a415c804868501c6226418f80a90b9e036c0ed81eb00061b5c75d95f320ca24b409b85fe83d732a4223833a83b713bc85940a98792168492e80a903b61264610833a83b75b4c2b882b1000625242fd419b8e321c9439380db09c219ea0aec6730b4e26b4ad84143883e021c452410d8e321f3c90f8747099a132c6a08a2b0ae249cc169900881c71a148048673056a106a017c3a3005d037e0bb897e81631c9c33d4053802621845f440138162037c5f588c900a62d4c0718be300262db48b79029178219149b38bae8027266c75b84d70025037e058888901be2db4086809281bf222404980b1065e235406f8be700a62d4c0718be307a634844068be505be08945c2413d865e23546b783c12afe04343c68f11089a150c46e41358ade18b2086c3c111aa266c6b39229026a043469040df827a2fac058875d01bd02c60588be1005a3d1c00e9156816302c45e080c9a37e3d1a060c1a706c1004e09e88e10782107c0098e0d03364172058c02d01621b740ab885f11c20d92058cbeb0b6a050a029c0b114ca014a058c0b100a613fc8f640b181622cdc4fd80c117c2266c46f83fe818302c459b8d450f122f9c4248be5175e03040168ee310fa2f4496a8bea818302c459b88d513f502c602986450162081c5d7853517ca03041e2906d1af62f9c5e882cf005a03240ae8f7b18fe2fac22180de82bb3abc5f340c18a6a2f941038baf0162014c32280c1077250646bd8be717a20b3c01684491ef63abc064c0e317c61ecc3da889d17d503060718b6d17c62ebc29a8be50162048c029864504de2a0c5c289d917ce162c2718bd1098227f450f8983128e26e4b8c965f201612b4258855f017e030406485d702ba03c40f581da8abf0e5c4a2834703a21cac1ad4535840e363a271d3c10a6a4182167c0b11dc62eba058cbe111da0b3a029c0531782081c0588be1059f183c1e588768163) (ReplayFast.packedGroup 6 0xfc201dcbcd23da320a007c12d00b62eec058800f023600ec04284e30a1a281a058c11b17220214604800f16862f740588cf716bd0216058808516bd02c64ec803a810b00ec3be808505162e42042c03b0efa339c5bc805b180208540078b43073600ec3be88eb1aea2eec5ee804501fa337a01dc085016200ec3c08c62807702c4042803b076a35fc07584f328021d9c070838881d7016c0078085016200ec075860519de2d0c5dd825310e2168460085c10bfa071409b867f022e04f4001826705cd04f63908b5f008a3a94893823b095a36dc0d64137870e049e4078a4e81d71684618403b80b602c4042800f0b42181401d83c11afe16cc2d085c10bfa071409e403b96be003c5a18b91073600ec60b805b0162094c5dd85a10c0a30045bc82af2a1603ac1fe81270a4217f43388df320c1049e2d084d927223d4c4dd40eb96f2016c01d8c172a1630041578b5f001e2d0c1cd80b10b42181404280eb01e617f42798db281d7303c02d8b5f01621684302800f168600ec5dd8253008a21c45fb923f0e1202fc83085d50c8a12b41a68f548163003c5a1805b180200ec5ee80b101d62d7c1af8aa117762e445bc82af1a9a011407e923f017e452c7a340eb816202143c08f48816300ec5ee8085001e2d0c02d94e501622d7c3c08d8f07960134230846d01d62e4407e81bf024e2de44db839702e1049e2048769192103ae1e58781187208da058c03b17ba539401d8f470b4602c45c8805b180209bc0078b430076305c0428885174e1c7c1fe8f21024e01744ed82af1ba61cc439784ad0f660cfc19a40b18076305c0428f470b46128c9d1408580763d1c01d8c172d3a016c6008c0900762c4c0078b43010a5dc412997492ad212b422e8b5f136a5d2430787b302c6349499f40859812003c02d803b0dba05ac3028085100e168c6319285016233cc0b1851d098e4bc48f989e703d21044a7740b18c0a4f0407586710652063a042c03b18121b740b58605001e303c2c5805b182e138c32286710a4213646fe8a1113f21b9c34a93c2801f00ec30980851a8a21243c48c09001e04dc0b585a10296434c81289e50161052e01d8f46801f00ec7a380851a8a1e245dd884900b6052c01d8c0902d62fdc42d885918022c4c6078613182e003c0a9875509b21704a778ac32be61ecc4428edd174e288c2a785c51ec9054e6078a0b1e9a374c5118f65110a3b745d387b30e2a01720a5c05b180202144248c09007635143c48b13177638745ee8f4714ce5d24b518a0a826f00ec04283cf1e8e168c611974904862172042c085023700ecabb803b182e220c6468bea810b2d7c309805b180200ec60b8b91010a3024123918111d6303c6fb8a0b1e8e168c4f68cad16f10216042803b0b463d1a042cb9102a62de45af839500b6300415786131ea6054c01d8c17172246047308ba706fa1df497f8bbb10e22de45af8395181e184c0918991137627cc5108433010a1c3c7a3408597ee2f74a72928f1eaa1bb43228a910ba207bc256847280b700ec7a3812d0b46021408d814b18121c5c02d900513ad016e09680850076052c604871702360df402685a3182e016c1e59033110a2e9c3af83fd067240bc19a405b9722052c604812d010a046c1be8b4317ee168c02d8bdd0076305c5af839b03320f0409b86672b523cbc76c419980761c5c08d805b1c8246d4a9a84cb1a2905c611d90ce829704b4042811b06fa016c01d816b249a27640a5416b82d6303a08dc05b00761e0c3bc8170810b502c7a4405b82361e0c0cc80850e2e4e0c0cd805b249a41042fb8605196e384c0fa8de68337046c042860d2081021608d8783010a183411f4085977606645af8c0902361e0c5a1924d11d6339c5c88d7516f2091c0428bcc8333276408d412d807608f208dc03b047a181409692051e920d7c70e88ed120a1de46ad8739260e36ec08d88b6825b18140cc85a1033635fc1be83c10e3221740df812d0672132c07541bf8076322460b419b8c0a066c38d871d27c257e414f419b807654d401d85a110ba0ce426587790c0a07640b38714828f0bf4507413583e209aa01dc99b00762f740118429026a23440a3819b297a06fc60495af2ad221d446989e31fce0f3c4cc87e91f0633aa0dfcd910337051c09a88d1033632ac6c5910d2282119c506419b807604d44688c0910ea0a2c1e6814a828f266c5dd803b17ba008c21481350f121df45af8c092ad208047f382470fd24e045c8413d82365cb43274135826a2eec01180931336235401d844308522f747bd8fe8826b30240cd8135028e2d0c5dd899b17ee008c009813d13be235401d8bdd154e336209ecd9116be0114600899b10e225cc719851109b21bf411d813d035b2d7c5bc82af074209f20cdcbbb026a051c4cd8b4310e2008c8f68bcd271e4ebc4e98e3323ca066a09acc0f1776266c5fb802311aa012c1e691ed179a06b46048ffb18024e3c4e98e3316361364197880d1e22348409a9140835b008c009804b179a2eec4cd8bf711aa303c6eb837717b9066e6c88b5e828f2d0c607853b16be2eec4cd8bf70046004c0cd8b79028e06b20cdc99b17ee2eec5a1853b16be303c0118013033606b6604942100762f720cdc53b16be0e8446a899b17ee008c00987170ef2066c5468bcd1c5a17dc65b82050419066e29d8b5f1776)) (q (ReplayFast.packedGroup 6 0x4c5f48869146e27e45168d1f145e349c0c48be117a2454c73f895d1e423d7405286ea83f32e140058bed026a2f9c0098be917ca1fac0fc8f4b16a507e60058bed03f22f8c733915683f30ef40058bed00262fa48ab80c119c22f04102879b175d002e0098be922de31dc4678bc10c8a002c430828b17c501fe46c807f2756294203fc8d926ee01fa0c9c1b5091904d620f8f3e80c30ea4283806103fd044e28c92ed057a294207bc11322de044c07b84430125044e7a380e317da03dc21581f917ca06240298a2d1a3630fc68f843d170a0b7c0898ef3256a08642ef41138036038c393805c81ef004c5f4811317c607e45f2813517d600d44318a35191628bc6e980f70e4e064c46387e90ffa1d5c5f3823b1b7208140ec908e83273d1c09ad16f03f204d46c48be6826b2fb440e9157203e43347c995670832005a089c2ad02260b3c5cd4113855a07e4393801b00262fa419b901f057e43347c98815116a0fe40c994b920b20a7c08984cd05661d345b68205044204d4612839117090ab60fc872700362fb48b88b9b203e43347c98193002e416414f9567099a4a7441b82ad07b503de07b8265a19a3e4c0e08193002d03de07b81f903122e6c13282bb059f22048b78bea857715dcab386d684cb1ff40ffd15717d903de393801b01ee07fc0c482650a021b42132d01f22de024a0fcc7270036099440682cf21c603dc0fc82bb0dfa3a9452884f6859f10ac132880d059e168417282ed19662e6c24b916f04c90bb600d92e885cb09941578b8500262fa437e823b04b22d4c1ce8d58859f20343938c6711fe07fc6e2898684cb3d1c167842b00262fa40c48bed0e4e006c1328865145a346c61f8d1f05ca2e14176805d02ad0bb677992b50bbe22cc26c8e2a85cb006ca368ef3256a177c45984d90fd23bb2132c01317d2062400d839305be2e14199826528da0e3477992b50ea50b7e0098be9073e0e741cc8b3716a62db420f821f01dd0b3e5f6887d17d6055c19b82bf15c50b0e221901e855f0624009809f05be2e6c198845328c61b8417291ed05862cdc1d99271055e0dbc13280f12c8a379c3c983ea8587062404f8beb05ca47b416f8b9b0dc22f9c1678b6d0662114ca318b5300262fa4161812305da2f8c6f384ed01e10bb610a94a885cb004c5f482df17361b845f381890586027c5f5803510ca28dc4fc869525622f8216fc09f092d0b3e009809f17d600d4161806317a21a545f484491ac603cc789418f838a063a161c44921c506ce0d781b30bc10ad602381dd12290ace7d084cd0e9a089c1ae8508856303b49fc410d857a0cc4227810d07ed0abe1d983310d590a7eb2e857084cf0c1c130c1c70aee000a083cd65219a2f8c009884b10a20c2c1928b530f1e085413c871f04761ea403883f1067212843ba4071857a0adc03880030a3e14a40834225806a089212ec43f14bd06260c48889046f0d5c7a34207a19a1c7c09441b7887a05aa0c4ca7917d505ae6b18413143630da05bc3a90652293c2438d03036e0aca01ac01317d20e4c12e818902d62f0401a8b53074e2cdc0f38611009e3e6201ac26704ba06240b58bc104c2235c0098be905ea2e141cf839d166e2d4c3088035016d05ae4448093031209740b582071cce2f8a103c18900262fa41038b37073e08da103c25d031205ac0098be9175e079c204969310c22f9c1038a2e82d7004c5f48b53074e0e7459b816b17090a4e430828b945e349c145418984ba0624136c409211d062612e801317d206245a9839d170a0ca41d38b3717c20e4c4448363186a02fc5e088451c4a014a0c4c25d03122f8c733908e83132f84009826d17822fa44308a2f1a4e22248f6825d067a0a4c3408ef112ce0b2c0c4429384ba0e4c44487b517ce0c948478f470812110c46c8488851741ac2dc426d802609745f4888904da2e141cf8b372b76024a136c26d04cf099c5f342878b161ed497b8edb05da0c4213ecbe3040a36e2136c25d111209b43308f4684db0974add908684cf423c12e839300262fa47338ce104e22f8a12ecb6d00262fa41d28b3707322e141c9825d0bea421a11bc237170909760098be917a20e9459b8399170a0e8c5a983931112423c7a3843d0662246c6d38ea910c203cc0018a2d27724d72121ce370b75082e59b801317d222445c2839f0656082c6b3836716a64ce47a587e91f7230cc9e5418991122a0c5e091ed097e22042dd818904b908fe76d8bae847b08f441587550ab6075a11ec82b104e0b3429c815e846f22241278f46844b004c4328be8841b004c5f48861145e2ebc103c7b50cc908065168d1f146a403491b855d20fe4d1a0facc0b00462f920f5cbe30046300a068c5bd2bfe03420f4c43b0316268a0ecc3372255073e6e08600837f0ff46ca833902ea0fdc99682bd000506b6164815e83370794377419998262e445268b42831f4354726417188ae115400188090f92326c2b787ad07ba227a0b5c1e7075a102421e848b11de0b420b1c81514a1016602c831723ba1edc2c4864910421b9c176869d0622054e03d897e82970f24512413d802604de441802c82130854baf40eb8212008c075412d922e0582031c06314a1046e5b380cd1661042644485b5047903f669088d5076a249c2838da70aee2c0a075c87f002502c653c800e810b34dc084405b82de) (q (ReplayFast.packedGroup 6 0x2a0c939892f0e32191424990050dd61b9c6328b850352160c0a7402797da2f040c48be100262fa45f38861145a30fc5178d270ea22a0c34a86a70d4a044c5f19273125e1c643e78645092612e48028c650c022e140798399004d044e5e0818917c2004c5f48a8301ee2eba086c00717d6025401f40a5800e2fac01f80950312004c5f48be710c228b468d803f000e2fac05280a917da454c3b840a9881e233c2219229117e31cc7cb40a580262fa403a8bc117a206245f08861145a347c6828a35191628bc0038beb007e103c1e9800b16da2a0c0d9815b014a2fb44678ced17c61d5c17f82ef03ad02965e8818917c2004c5f48861146a322c5168d1f036600fc1e9815b1226341454192270eae0bbc0a8834e807f001c5f58751001600fc0548bc0807f004c5f48861014a2f8c5d784bd03122f840098be900162db45418a2f1ba6331410b803f122a084c801403f945e374c6628215097a00fcb038046807f28bc6e98cc5041e085c7488a351c66349c25e85130a1e14e426e803f0b7903de25e88610b161e6c6658a2f146a085410b8e3312ce144c19682132901032e4678afb1e3607b2052c00717d6038c46780530f9e33b46a08ca30103154422d4075800e2fac3a8800b01510186467831300a7233ca344007a10e22240038f46804f053c1ba4007800e1d745f340078026062401a888917d2002c5b68be110c628bc51a8a371a4e40344fc8053178247b40fd80070b1203dc37386ef0fda1fbc0d5819703dd001e0098be903122f840058b6d00a62f04013803510c628bc693888923da07ec51a8c8b12e628b41e987511506001c0bb8b5312f202041fc887d17da110c2dd85b9219a0d0454082ab048200fc24a80751d7e0182040ca8300262fa40c48be1004e00d44318a2f03f6057c6938c65146e27e451a8c8b1bb21d44040868106860294190849500e9009e20087bd0d01001e0098be900162db401a818910c628bc5f08053178259b45f1871911123d1c22191ed1a4e16e42dd819704de07ec51b89f9146a322c719900d1bb21d445418161122e258c0238007007e086c249849506860ce403a83f907e20fbc3f490cd00e205a482c87a8800f05844d7815f000e09240138297133a4eec1398eda814b1fb4139405380162db40098be9006a06244318a2f1b0a28dc4fc805304de029406587ef0fda28d48068be1021a1004446888f0226162441686ef0dce0c440d58152822709bc0c48be115060a5c11f410d80162db40098be9006a06244318a2f1b0a28dc4fc805304de02940658a35201a37645f08a8306860434449865b06b6162c5d7410d8fda004c5f480350312218c51b89f917c22a0c3dd87bd11160572065c013031200d45f48be1083a1974201881f02250296029826f00262fa40058b6d006a06244318a3713f228d4645900d145e37646c28be1014a03dc08680cb083a197420188230227447c92a410d88020b141a140f78b124aea065ca83052e0ba43ab40a5831234cc5f04053819608ec1e98b5300a62e14198843d0ea203dc052839121a6045a052c331087a062443e8bed014a0e440c78e4c81970f4c5a9805300262fa401a80f71b4201865c28331087a1d440c487e90fd62fb497688bf00c2029455586cd0219029619881e304d60dbc83e83b300cd018621e88bf25da0cc46d3839108ee09ac089854c80a7004c5f4803510c628b461f824706e20dd40d7815b1e95002e00580a517ce024c0308be500162fac0098be9006a21945168c3f145e374c204805320262f8c43e8db9041a2fb41028bc101de082a029c4090656002c5f5801317d200d40298865145a347c5178dd3170a06245f0812b178247b40658e7f0d9202fc5e88367039a09f2095c0f701e1032e204832b00c22f940058beb00262fa401a805310ca28dc4fc8a3512e62e140c48be115062f048f68e7f017e0d9c1b18205077e0ef459b8b530196091c13c8d5d061a0c3c095819a814b002c0528f4681bb102419583671e3e0d8a052c00b0eba024a030c0a517ce1fec030918b11b2306c9349172814b002c7a38189001602948f68beb00262fa401a805310ca28dc4fc8a2d187e2e145f080dd04763df4871869525610376029800b17d6004c5f4803510ca28bc69380a5178206245f080dd108a02fc5e8880d04da1c7c5168d1f0dfa1dbc26c8c5f24a636bc34a80f3077e438c7738617262211c4b6e40dd8312002c05291ed0e3e2fac0098be9006a014c4328a3713f228b461f8b8517c22ebc7aa869521c611347be844b04761c0c00140a5801603dc0788c670656024a030c00b1e8d014e0058beb00a62fb4224816b210d014e792800b80262fa409a8be700162fb405282db00a6018411d81f11b821614b568be480a702941d4800b03122f448a98053145a347c2f080f31b4e038a052c00b026a2f9c0c48be100262fa40fc80a50286191406e91531eba2eba06ec00b03f2029438f80e3077a32440978ce0814b07e438f8b8500162fb40098be916a60e744348a2d1a3e029404c80dd043221746e080e30e3e107c86682bf087e097435f8a430e0503760c48be117a24f2c91340a58016191405280c103fd02960098be9083e04d45f3800b170a07e40528be305262f02052c01317d22d4c1ce875117da062493980dd0c8a10940528e2304330cac0ab40a59782) (ReplayFast.packedGroup 6 0x854109827f122a162cb4540898e4e2712028c32921161634985403f914a0fe4a4d40358e3615f2005c7fd119605c445f4007807e2fac0038be5001622045cd8f470027110c871400b800e2f9400580a5007e2fac0098be9006a01445f686cf10ca22045cd8a2d1a3e2f4415781c70382022434a8f93101a4aaca4a400b807e3d1c5f1803f17d6004c0058b6d011e08544408b9b000e2f945f486e129522f9a047c00b16da00fc5f58013031208945178881173628dc4fc8a2d1a3e30fc6c28dd317c601440d28695006a001c5f28be917c22a0c5a98a6d170a02945f686cf0dc22f445f3808f0f6a1074777872d041e0d2496d82f8814b00fc7924051807e3d1c0038be500a21a540098189007e2fac01a8be900162db45f08a83055e29445c28819014a1ca49008b53175e219c51a8a2d146e22041088e33187e27e45cd91b90dc22f9c7ae858b1b6a195c32e8a9102c20d844d79432814b00fc5f58881000e2f940288a511032112c366803f17361b8445f884300eb1c7c15e833f00ba2c3c4f381550a9253aa028c013031200fc5f58035000e2f945f4800b16da2f8454186d10a9a3e5c3698865055e15cc2b78a2f146a3614440900d17361b842218be700ea2f8c028808f0f6a09bc20e871f15b62ebc29880df050d01d62b9800717ca0994a4a4051800e2f9422182af203e09a437e403f800e2f940c48075014a2f44097803f011a445201fc00717ca01d40528bd1025e2fb401f8051016622145cd877b0376071c20788a3067213cc4e4921f05060a1424340b380ea00fc028800717ca02945e8812f0166004c5f4800b03122f8490c8b9b081e4f34557929102062f9a028c00717ca01d40528bd1025e2fb4059801317d206245f086d709ea15dc28b8be7175e055c7ae840f24e900fe01f8be711ca001c5f28075014a2f44097801317d2002c5b681890e3e1fec3e493bf00a215942b7886116a648648b98a3507462e6c2208973081e041a01fc00717ca01d40528bd1025e2fb40c480e302ae1c7c01f86d709ea15dc2b78ea519663f0c05d403f800e2f9407180130e3e01d40528bd1025e2fb440e8157081e022c22081c1114600fc52a8d1309e61e4c3b940e397c6001c5f28075014a2f440978bed0166004c5f4800b16da038c3f4871f01962e141cc8863146e27e44428b9b081e009c8668153011606ec0b5803e82a7001c5f2871f103a06245f080130dae4e644888ea5175e518414690ed1b69038e0098be9000e2f9403a80a517a204bc0058b6d01962e141cc8863146a038c806815281c702945e8800717ca01d4097801317d2002c5b680cb170a0e64071840f004e218c5178dd91ba645c438f888903122f84541808b03764f3401f82b70142083c10b816b0f321b6c322900900662f020b5c4f30eea179c0aec28f2c11054e38f818917c21b5c2bb856f175e45fc3d4412fa6ea2942052c075000e2f940c485db0da2233c9b2800717ca062403a85db0da2233c788800717ca06242ed86d1055e2e140098be900162db41cc8865145a30fc1b8823b089a1b4c2b986fc80eb001c5f2801317d2002c5b6810d17da029403a83a316a6001c5f28a6d22ad01d60098be900162db40038be510ca28bc6ec8dd3014a01d45e8810d17da02cc4448a830e3e455c1e9840f087a0cc45368a5507de43348f48b53046201c409787a91e2a03cc1c88765243e2f8c0a7c215014104be0098be9000e2f94052810d17da002c5b6915714da2d4c3d987cf148e2f8a052cb85014a002c5b6801317d20e640038be510ca28b468d80b3021a2fb461f8e29146e27e403a8bd103122f844ae8d1f145e374c4428b9b081e2a0c5f3812f17c6053c32288a522321ecc0bf94c703ca1bb49a387f11e4207ba0a7c39910ca28b468d8c3f1c5228dc4fc895d145e37646e98a990dd6160c0c6814f03ca0c8ca63414f830a060c1a2412f8166004c5f4818917c2040e9398103175d045e0f283610dd902960038be5021a2fb44428095173501d60038be5021a2fb40528b85110a01d45cd40a58312001c5f2800b021a045c90c8b9b087a103c0524113a19a3f0a059c189000e2f9434a810d22a62fb40058113170a045c90c80b31735045e00380cb17c9044e0038be50d2a04345f69157000e2f940c48695021a01d48a9410d919e3b9a065c71f04be1c0c52794631296038408c93e5286102ce0038be503122f848aa8695081e01d45c2843d014b0cc41034075881e001c5f2801317d2002c5b681890732009c03a84f509e600fa03ad0cd1b820e6438f85f90c0203cc4328a2d187e0dd411d8775016606f408883f3056e1e6436d90090c3d00fe866833907e20fbc0b782bd22e5009e38f842b04ba280c381400780262fa40058b6d03122f84541800717d600fc2078075178202942ed80270856110c21e825d17da2e142ac839910ca28bc5168dd31a4e376468d8c3f281a0dc4125824d01961a9c0dc9297128607f47f68be324e619146328e8b0209032e215840f1e7e1dc2013c075178206245f0801317d204345f38861145a346c51a8c8b201a28bc6938dd3000e2fac052803f081e0f4c0058b6d1506032c8668bed1b821fac01387710eae4a5c177811317c65c648ee81771342101c41a8b371f1a2e1421b8f57184a0a5c11e411383122f840098be910c228dc4fc8a2f1a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x149429683392cc101960078bcd0606008cabb8c130c8a02c405d825d0a5601943218c0f0d2a1acc9e940bb801e008cabb833901e60c0c6098c3707e20fdcb308b7907f20af42a388350c862d0c34a88052c8a2f745c883991e2502c601195770e4a14b466080df038a0974075801480fb008cabb80bb01c602c403e40e39fba03f433884048163003c05f86451826090c5e6407d8606008cabb80b1017619145e680232aee1c942968cc101be097403e80eb100a038c5ee40eb857a57cc2aa94ea80fb008cabb80bb01be0974660807d07ee0af440240e3801e304c195833106722de45c88cc107321a5462f8d4909b2346203ec00f01760c0c5ee80232aee304c05e8cc101be09741f88f3b1bde01f206fccc10e4a008c03286b32716059cb8140c9801e2f3460980bf048502ee18180232aee1904292852d067244ec19340b1867202f203ec3030d2a18a42ef84d9156e153c05e40658ffe55dc7a3808d00fa0c0c29586430d6602c438f8065181102c660b8f472aee023403e83030a56190c3598bf70ae62f747868c01117234f456787b3179a02ec05880f3244e276c6e98e91177502ee0078c130a9e12b466540b19e8e22e4b7d819f1a7a0c0c29586431e1a02f48b5912680cb55a4032407d860620146cd96810e4a05d2032c00f18262f74a728636805700ac5f7404f8046038a016c12f0219003e007813f10be221c44280070046029200ec023000d00662fc84390bf9003e00c80b101d600744cd802d001e3ea200cc00f0572001c00c8176806f1c7c15e833f09e22c3a00cce7b001e238403e8c5b187600640ca83f50f32348415c813c8033003c15c8007003230ec470807d032a316c3cc83f3026e204c03240199876238403e800f0d12006462d80370672226c1f3825d0a521ec2025c14728ea0fca01bc85901bd006673d8c5b187632640ca9440801f46fc00785a302ee04aa007d283001e013c0ba816b02de22d409e400f809e0324869872507da003c3d7849b003242c493e4019809e434c1f68725001e1ebc24d85232506055c19580190176001c3478107026d006602790d307da1c9400787af09360cac30785d525fe523a007c04f21a60f8c1f680c9006e42c42aa8c3b00de0b740078019229623b40c98154801f032402790d307da00dc858832b1876003c025948e8033003c347887d0031012e02582d6806f434c195804f006e175c2e88191147500de02790d307c60cac941803702d6032426384cb027201bc16e81710ba6523c1be92ff2ae606d40c2815482e3434c02783e30192183c3098c4f02e212320c2cf970e6d05c64378486827305ac027806902ca20048df87e6809f05ac064819721a60cac027879907e643ac09c84c729d504e62eb85d1033a28ea027c0c902d6065c8699283009e04e40a085d702e202d605a84168283131c0a0806e82e3055c0c44139a50603240b5819702ae013c869832b291e184c97f813902e20adc15e87a500de131c2a7804b0aea0df48c088370ec6206a0b8c72507e61ebc661849b0ba1055e0b88c488273105c13a80b59132402415b83f2809f0324941804f033a067c0df88a50311013e064816b032e013c24d87a52162175a027c0c902d6065c8698725006e1ebc1f0804f016a05e445a881309fa42f42e48262816b03240b581970e4a4a0c3d781710279013e94180c902d6065c39287af02e2001c03481850ba500de0b580c9016a16849418139006e013c0b48196809f1684302909f00d201ac39284cb0936126429095f30bfa17e42d380e5263e0d4408885770dad00de09c85a1250605ac064803700de055c0c7804f032f0ce47b8805c809f16849418139006e01bc0ab818f0c0a05ac8698725098e148c19593c10a9e076caf98f63291e3d9c2798003022232ec0b181bb057647dc0279438831f02b486987250a4642da0a0c8590672126cac8403781921684302813908160adc1f783f310b20ce4ac88c49094200da09cc5a10c0a05ac0648795031e1e648f98c9100ba0fcc0cb806f1876141482c82dd0272066c2ea927f04a613e43158cbb028258020cdc6050b42126412985f90c5613e209cc6050b421744830849924fe17f409c9600832f01a48588760831f15543fb416ba37e003c064901f02d605c4071418981c6003a0c2d00902ef21fc0074171857a0adc1fe92231fba000c2b7932d07760fb4a33416b8192407c0b5817110b25e3c19c4171a1a605d41fb416b8192407c0b5817121a602b41fb417182e205ac064901f01e2216419583390f62126c2e88613291e49fc6ce417182d60324858817700de05c41718c3b07de0fcc347832b25fe49fa0b8d13b1ac905ae0b5817102ef15542a387ac82e303240b590b1203e03c48df913b0d1e0fbc6b2860f067214144d285d482d7032480f80f10bae13547ef41538a5e418c2a385d68193054c1f480c921a605d40038443026d032694184430b460322032c45708aa01920a9c153237e05862218f4682af1814a6941538b464a0c07ec5a304ba22e429586711fba190c89d82b704ce0fd442c9714816b02d464680fd0279041e464841682071c9c0ec40b5816a003c15c80e390fe001a015cb6f17862d545d8802b1671037e392879d02d20fd205dc5d11476175a059c13f174902960168c14811f4a5c8b08e91097a1e6c64182cd2c0e) (ReplayFast.packedGroup 6 0x115c4e74075801e00dc34a8009000e21fc00980111826024c7a3815900fa215c39280ad00ea1b3452886bb057a1eb428a815323da21844a6862480fb1eac03887a880eb003c01b81c10d2a004c004800710fe304c049807500060cfcb524075801e0024003887f006e1a540098c131e8e15bc0bc96a480cb0e646b38b7880c7003c003887f10ca304a00ac0090126004c38c87ab057a3d1c01b8a51002900de0048f472096024a00ac00f0012001c43f8bdd1826024c7a380130e321eac00887a900e2359c5bc82bd002a2e441cc84431d3e15bc61786d320c621945168d1f14e22d0c01b83e10e9a1d1c5578295195100de38c88a307f231446a9401588860dac19892ed1f7a093c6d88aab27fd004e00780110012001c43f8c1301263d1c00a90590fa21f1c01e8c1d081a11440098c2f0d2a00dc1988e9b00c606dcad6851911462d7c5bc816900e21b4c1d1857317760f5403a4037801e00247a3800710fe005401e809300261a543e38451185e110c60e87d120b200446098065057a480437d803721620604a758dc10e7e0ebc0c88bbb0bae01d68f68fd280cb003c5c88c1314a252545ee84d90ae6007c369893502ca28dc6b3886507322de200ac7b30012024c7a3801525da003c0048f4701260cc4003887f1826093c0db8c2f18fa246c6d58a5101e637bc0114015801e0024003887f1826005460e8c010f66024c5c8807d00ea022c001806507260e641cf8b7916860cacadd8409143a05ea032c00f0012001c43f8c1310c6003c5178dd30e5a0024003887f18261cbc51b89f9145a347c61f8d27146a06945ee8a9b01263d1c0328c0908a2004c61784290382007c4ff92db069208046b380ff16f20b1c10782170f7e4a3c17c4065801e322c806800710fe2f746098a9b110e3c94b668e170316268c21d80651775022e004800710fe1ecc00a8b9100fa01d40488f47117e231c46d854c80eb003c0488c1d0012001c43f80111826221c0498f471b8230cc00182bd030201d45bc8c7d18120e6418c8863061228b411d8c3f1b420dd41b881af02b501f600480911e8e023403e8a51118d01f600787b30012001c43f8c131802332c00787b30012001c43f8b9118263004049808b0e5e321c51a886307320e7c5bc8b432b7601f2045c08d0f66005400480911e8e022c46d88028117003c004800710fe2f74046808b182630740088a9b01263d1c617842910c228d45168a37201a347c4fc801f069255a4604871f0026292c1378bbb10e24a3c1ad409180120584049407da75e05ea032c867145e28b46e98c3f0e5a12c4153402393fe2f7200ac00901261bdc7a340118012024c1618f468013008cabb8065002a0ce40ba82bf0e4e00243d88ffd0a560972004c09b001e008cabb806502e6200460e80970c42005419c817510fa002403e801103e6024439394fb000609c4899400982e605b400480ba812f01940119577002a05d419c817302da025c06480bb82021cf431c80ba8193019404b80232aee05cc4008091002a05d4393833902da188403e801101761ecc3cb863b281e15dc3468f8f1ce502ee393955b276601bc00190ff22650046011957700ca024400a8175057e18e426280108123003caa640118c4201f4011957700ca05cc4008c1d002a05d43938339002221f44308a351de2322c1028103226608ec0488df71b7e3022008c0230022305a04dc02300ca03ac04b4015801e008cabb806502e605b4310852d0b5e02ec03e8015014a305c064863b10c228bc6e980df0fd2200460e81f304aa1ed404d872d03ea12b4408833481bf1c94b4397b08193003c0118015014a1884abb8065017601f4296872502da18ac6ca850503e64db415e8b0f0f62302c3f4886101371ecc2d7852d0e4a28d404d8c8b00de1d542a9929e802b1884011957700ca02ec03e85af0a5a1c9400d817302da21f404b87371b2a1ecc2828c1d016228bc51a8dd319161cb425684ab224e136400a8dfd057a2c3c60440b1801e411203ecc0110fa07aa032c02300ca03ac06f4065804655dc19c80b100fa3264181832701d6019203ec02301d602c4011957722761494659807c8163008cabb8339016214ac3d2825d07ed02c601195770162190c31f8303057e10c48758c988163008cabb8339016215dc77b830307761914a2e8fdd04ce0fdc15e8805223602f406480eb90fa0042058c2b7269a0fd418382e30f5e215c1308642812f008cabb816d0c62025c0ba87250161038e43183312bcd026e5178a351ba6322c39684ad1f01025e0078631004655dc0b9816d182e304c19b82bf0e4e32cc21888010aaa43ac607806f2cc60b844a7823b013636fcb568c0880cb038c011957700ca05d43188cb280cb008cabb80e3067203ac0d0819f0cea3264032809681d7008cabb807d057e1c9c74040e3804655dc392852d01be05b4058c1730266003c011957701be02ec05886451826038c3348bcd275e400a071c00f0046304c6078bf729ca4dea06fc01b00f902c600d807d0a5a1c94011957702da05cc05d8133016102ee0b9816d0b5e14b43928101247257cc037851b000502c60078c0f004614b43929577182e304c6008861145e28d46e98c8b01622adc25685510e5a01bc3d99590816313642798dfd181101f6011957700fa02c4071806481630c0c45c864104ba)) (q (ReplayFast.packedGroup 6 0xdc1958fa507de059415b806f09921d341168f4b16bd00de00780410012001c43f8b9100463d1c008880d012622d422b80150026300401e8c1310262de41cc8037095a418c26584c92b2205ec037960702ca2d0c43381d5145e349c2dc85bd0c8a02fc0d14037801e010401b8009000e21fc6098b9116f20e640118f47002220340498c0900920024003887f00762de2024c8b508ae005440a87e910c628d4645875509b212ac98087a5037a0fca01bc00f0046006c004800710fe3d1c008880d1812304c3f48dc1006d01060078009000e21fc5c880231e8e00444068093116a115c00a8013180200f46048c130fd20fe40328041093a1d3410288672b7e28bc5af8dd9045a0122020c00f0012001c43f80410126008c0088f47116a115c00a880d1812304c3f4913b0a4640ac255404180460024003887f1e8e004404988b508ae00540098c01099244ea01bd5691fdd008e004800710fe3d1c008880d012622d422b80150026300401e8815067200dc7c983f10046018c5c8804102c6230423e81c880c70ce41c8838b04d60a3c14287488083003c004800710fe2f740498f47002222d422b80371f26028c19c83f1101a302460981a50fd22a6c0328cfb0eae1d5486b824d046900de004809306723d1c00888b5037a05bc00780091e8e00444098093000e21fc40688b508ae00540098c01007a1cf483190cd07f2304c3a6820503e2089c1c88468802b215c393872502de065a009c009000e21fc7a38011101a302404988b508ae004c3cc807507de52e41fb83f900822e44032801500c605ba00ac0090126001c43f8f47002222d422b80130f3201d41f7880d181252e40208b9100ca005440a9301006d01d600887970f660054004809300ea153c51784ad1e59016e19c805a802700540094065801e01946094075801e0024003887f1826024c19580e2802b00247a38011000e21fc40687e909b22b2c6458a350161004e0048f470126004445a845700260ce400a90cd00b500560078013004600240498339000e21fc7a38011101a302445a8457182600540208b9100cb0e642048b78802b0fe4009800901260ce47a38011116a019400a816f07ca018e00780091e8e0044003887f101a30243f48c1310ce3d2c6d08a2f16be08ec6ec8203040a087c024c34316f10056011800901263d1c00888b508ae3e4c051801502c6073a00ac00f0012001c43f8f47002220346048c130ffa307445a81a50fd22a6c00a4023801e00240498339000e21fc7a38011101a302460987fd183a22d422b81a50fd22a6ca5c81bd057e0fc403180a31a7e019400acbdd10ce28d46458c7b0701004e0078009000e21fc60980930036004c3d7801500920f94031806500ea03cc4318a2d1a3e01f46178129004501f6004823680eb00247a38011102a4c040078009000e21fc5ee8f47002220346048c13116a06943f48a9b110e3c944318da1146a28b41268c8b187e0e0456580ff09ce07a41b940658012001c43f8f47002220346048093116a115c5c88041001e00247a3800710fe2e44008880d1812304c45a88130fd20714b778da1047641f2031c00f0012001c43f8f47002220346048c1301261fa41c9806317220dbc11d8d170ead018e00780651825012600787290012001c43f8f47002220346048093116a115c40a8c1307e206f40da930100822e4401d8b79006e0e4c1cf8b43091653b446d9569009100de004800710fe3d1c008880d006e3022020c00f0fd2304c1c5839107265aba01dc00f0012001c43f8f47002220346048c13073200deab4800f0012001c43f8f470022203460987e90075005600780130012001c43f8f470022203460987e901260cac198854f16f22e441cc8037002a00ee67d8aca806f003c004800710fe304c049833117220cac5bc8399095a216c7a38011101a30243fe8c1d116a069440a87e91536176c0b193010bf204445a181992c0e28d45e6900d191610bc0a08bbb02fe0c0200ac0091e8e0044406800710fe55a46044013801e0024003887f1e8e00444068c091826024c45a84570fd21e94253801307de0fcc28c93cd065606f45c8860116f20e640318a35191655a456540138a46002489d80928023003c004800710fe304c430803700123d1c049801300761c943d582bd14a23a7c3d4856f0da606ec22b82b70a4601bc250800710fe004400a8c090eda1bf4020840d1145010619883e102ba09a200ac00f006e004c0048f47012600ec39287ab057a294474f85630d2a001c43f8c1317ba28b468f85e1185e007c61f8a35191628bc3d4856f0da6069488d84a70552124c03a801518022a6c6748db1172203fc0a8875710ba0cac5bc839905e608d410789328077003c03a80370d2a0024003887f0026004460980931e8e0ce48fa8e9f14a22f7401d87a910ae21845168d1f0bc201040798b911b623ef2020c00f000e21fc5ee8c1301260ce42f08f2101e62d0c05e80bf01b603648f68b790732010201dc0091e8e024c009803700ea0ce403e800710fe47d45288bdd1d3e30bc34a8015180200443d3856f0da6446c22b81bb011602345178a2d1a4e347cad78007003e136419c91f50eda1bf401d8db1172100ee1b58f2104d22d0c14782911776053406d803a811b003c004800710fe4112045c8bf1e8d01f68fa83f70f5a) (q (ReplayFast.packedGroup 6 0x6be06f839902a62de40278b7b033e00345b5888511062d9420781af02cf239c0b388a6835f06bc5b7419f801e037c1cc839300120c940278b7b146222145b2415381be0e640278e56801b003c08c800d0012052e1928e0111ca054a08cc0df0e1a067c01e40678006464408c400d8296003407e81bf001100360a5801d001a21fc033400d8296003406241bf910a220c0598c3b001a06d60f080d782f6035a0d4c8610c8e3a2206bc16d1932068c0ac80d702ba001a0a5c00f01be0e640278b7b1efe06a408087b3020600240da8b6f0b1621844108a2f061630ec0068dd303c2052c4418895110a3a445b281c701fd06f66c98423018906a63e78008830f117c43041538846052a06fc0df171a0724b80815301be2e3493b87d902d3220c0cc40df82a6040c03e8169170e061c07e887d17221f3c06f8f5d110a191436d8b7c81bf054c5b1807d074a040c06f8169170e20740c380fd10fa2e444308a2d1a36220c51b89f9146a40345178d270b161ca43868a6f001e1a544d88157004203fc0de864502f605bc37781a900de060c3d0970e837b49cc071815b1a8106a63538a570b161bbc0e981ef12a61fcc1aa82c904ee14f480141878012007403e810316c605a45c38861146e27e451a900d145e349c2c58153074a29bc0298061119e191407f8f550dde048434a869d252e22f41b087e9059105a60048a9d02a5037e0a98009153a054c004810300fa2d8c1d28a6f001e09bc5c388610b1628d451b900d1c6627e40b48f5d1b6a061c0d481d301be255c5c589170ef61c5c02385130f9e510a0b4c42b0d2a22bc7ca8b9282a701f438681d503ce06fc7bf815301fa06f400783930012239cb44830b063e0c6480388a70f6620842bd83790e22000c441816883ab075400441cf8856073a0eac88900fa040c0df8f7f16c62e1c4308a351c6628bc6938dd302a603f40de81010e1a29bc0ea89b10042023c07f41d580fa21844418889146e27e451a8e33145e349c6e98a6f1eba36d444286450396023c5be8b81038e44620e7c861146e27e451a900d0b1622bc7ae8db50396061c0d484870616208441587b90f6e1fcc08b415380fa06f40818101003a054c5c888cf039e2e1c4308a2f1a4e47449658b80839f054c5c888cf00fa06f4386839303ce122c22181b6837f06fc0e4c00b172506fe03e870d072606f40078325037e564c00441c782da11620e2c15b01c506fe080807d0e1a0e4c0de800f064a15a45c38861146e27e45178d270c8a06fc0e586eb0d361914081800902e2320c07f41bf872606f400783250922239400441bd8012103c0dbcb7d110e2214a1d41b594f200220d9c1650f5106be38681231efe03fc4308a3713f2041c08141a782da001a083d30d0d4221842c5928f188a28d45168107201a347c35785e1034e0d842f881ee80af1a5c02b41ad867a0e8c07541ab8e2e307c3bd95230e8d069612f894a833f0e5c01d419d8e3a41a20cdc7170ef6263a0b5c17b02d506560ab8de6824b3b340928526802f065400b822302d705bc037416182d605840014199913e22740b78d4082c719649a7414781c656ac003401b828e09a43d587b100361f542b78188809f058c0278b7882c706645b28443119e230445f8a7902c602a20ccc8870039065e4308a2f1a4e16ec3229666832705940714191861e0d4a0a2c4f30289050621e8140831f1c64799406980d248e20c5c6210d15005e31080168313188429740078c82001a0c2c63d000d05d60ba800682f719e400341798c62001a0b6c16d000d05ce0b9800682ef18bc00341718ce6001a0b7c677000d05ae363800682d31acc00341678cda001a0b2c52b000d0586361800682bb14b4003415b8a4a001a0acc303000d055e2d4800682ab168c0034153911200220a8c721003613cc9c940858d42021204ec09d2439051639284b882830ecc168413f876644ba09ec06d0a8104ee2d582e68273111468e4051875a014209bc719027504c61958130826743ac727412f919a0bea095c545093d04a61de8f8882331c7c5874071857e01c2087ccb50119042e2cc80f0820f38ec04640b1801602c2081cb7f00c90406ace801481ff590402040fdaa4e0292075c10b0125038e31d800681bf162c0e9895512ae245c023899d0a2607bc1a487ef0359036e3218006801f003c1d740c9801e0eda062c00f0a9502f600792c08177003c4834025801e0092058c00f018902b6007953e8147003ca9c409b801e39b204bc00f2319024e0078b5c8123003c5fa408d801e2a5a045c00f07a101f60078b8e80eb003c6064067801e304a032c00f1771018e007861c80bf003c5ed4049801e187a020c00f179500f60078b768077003c5a04037801e1e42018c00f180d008e007878a802b003c5ff4013801e1e4a005c0090ffa002c46587c914fe3b942108d41117e151c78540118e3612743a6400980123d1c0498011116a205440684570046006c01b833100260e441c583b104d5004e0078009000e21fc7a38093002222d44068457002a004c600803d004600dc01d8b791826006c198804116860e9460480f3023200c45ee4041821e017a01dc3310036115c0a290191d2e12743a6822d23b20dbc1ac8066806f003c0118009000e21fc7a38011101a024c45a8457002a004c600803d18121fa46098b910082) (ReplayFast.packedGroup 6 0x7a6207832b0392069c0bd816f00de0adc8f48e1108d63e7a0bec1e30112450c4308a371b9600045168d1f145e37646e983d3111200bc0f8817d03d22cec0f9cb2b029e2ca20f4cf2116a22dac0848bd4805f2e245c08b63165a2d24066802e82fb29e404481e310c228bc6ec8883228628dc4fc83d303d207c2087cbfb0fd6541a02dc05b0212026e9198f4b16e5016e4448b471fda0e0c025c17d1d25009e0ab840f228629e438f8027219a012c04d88110a0605840b9810f00b5012e26d82f70b2e012a0f4c1ed03d219147aa8bb316ce2cc40848b4c83e3218451b8dcb000228bc6ec8dd311122f145b490f9014107b65f78b8717862ce45b7810916a903761958c3723d203b406e41e39106076e0b881a6821f057406d40f7910a2e5a044ca7910c228b468f80890366220c04480f7077a107c07f8861145e374c02680870046043c0bd816f025201bcaa09088821f22943d98885173e2e5c7488b94810f055c38f808702860f6442e810f1f69022607b83bd01fe013419581e31c9203b47288c3708de076c04388830111076e011974b054906ce44296132a6505164418067028a2214b0941459a3e2214a99410f82ae05740a284aa814f029c06d40f794f203fc4418067021e31344428b9f17462d945cb80b981ee2e52057c7d702ae02e405781db000e068c0b0879f0f2e11c49ed406780ce069e20781a7223206cc0ac41e982ae069a033c40f02f605bc61d806f056e0c7cb468066834f103c4529119034e05740b2879f06720974571414782aa17442e9928d028d03ae92c80ea83cf107c70541e597022f1c92d88851e962e5c1448b4e83bb077408241d58d3a2a4437541059282075c082931a823b191c10485b90d2e007c1c292db03aa04720f1c4151932087c158406b8d3201aa0efc037026d076e0e2818502f601ba0ecc08f1729075632a847883a705ac452411182c2044430041cfa392527c0b541c582de07120d0c7cf113a33b40d087190f561ea416a8ca300dd00ce4308a2f1ba65c6451a8c8b1bee40346ec8d270d4a1a9c44280a1252e083c0c6803305d257520e5c7cf0f561ea4557953723ad043e0878a6a839338340bd816f211625920e3c653252907067458b44837f02fc887418d83ae06340af8323097e1cb203dcc3b00f506ce0b68c98833f29845d041018e321f3c45283f9226e13342eb80bf0201038e0718d5082f31bf4406825900261db20b3c64d20e5038e94281df10b902ee0b3818501c6181c93f928d0175059e0aa92c501c504f60f7836105e60b22096c869145a347c4418bbd17be137c35485de82571a5c34d8bde8233216c12b8e6e820706740cd84cd201253e2080c74d040a0d2a035c69d03ad003e036806b223230ec38f840f001d03fe07f840f0b3503fe2cd8101110605c4452815501fe44643ea816d034e05749874101910605c40aa81850b3605b488c40ff910605c40aa859b081e09742b781a72231020e42c87270e4a020a07ec85b239603c2059c15b0f5d022620480d7067e097400181731f4900363f480750fd602240184005801a001402a800880cf011c6f580de808f2164392817507e900360028009001a29e4048400f81ae056c78c800701c60704033400d82ce03f40028009001a003c36d81ae801f0024002800f0082059c02380fc801f059c07e80b30012220c0078005110605ec0b7806f001a1c7c06b81af01bf0adcac8825d02f253aa007c0b30012003400785b50dba1c7c36d80d70b3a22946a0842102b6155c78c812b2926134a059c16701fa0024002806500ea0034018819f11ce024444280b301aa03fc36d8005007a023400681190246037c007826f0c8a04b44fa8f550d3605ec0b7806f056e040c09e8101040a5cea096c7eb0b1604b416493bb13a23ce47a6939f18ca435c06781b3259212cc15a8512825b1fac5118a2913a23d344fc8c651eaa1a9c096417d8cb21954203817d133d06e632a92c90b7d06ce63d8296833f00140b380fd0012067c20781af910a02ca0cfc00d113e00220b3c009001a43c40b3419d8e2e3fe20b3c01d000a054e44380b2825b435c3ab8755049a0c6a081c31f081625aa044c33f0e3e02243d4816502ba056c12e80032276016a06bc71f101e06ca03dc07b0f510346441816e80f7056c0374005800a037c1cc804f16f600344428b6502a62de420788a5008f220c0b8400590c2011c06f839902a62de40278b7b110a2d9420780ff000a28bc69381191106035c06f8399001e013c5bd888516ca103c006839300f6040406f8399009e2dec4428b65081e003408188a50c8a320a03dc8a5033a05bc037831f20ca066cba584fa808f037c1cc819f02a62de4023804f16f622145b28a3713f2003406f839916de072c7bf81030b161bbc32286da808f037c1cc815314f22de2002c0df0732054c5bc819f01fe06bc2ed8f7f01be0e640278b7b001a22144418b65081e059c5b780472466037c1cc804716e628b468d8a35191640345178d27001e013c5bd8119024609bc0df8a5711661a9c3ab8755049a06e403d893d19c625fc93d84e9000a12540684047946a38cc5178d271ba6003c06f839914d60464091826f0ef6040408184bd22c23a442c585132bfe1ee40968046837f037c1cc8a6b001e013c5bd811902460e4c1b6875716e61dec08081cf0205)))) (q (q (ReplayFast.packedGroup 6 0x66438c923510ca1dec51a8e332e6a31342c58043016649cc0b5822b063e5a34b0b92668087010c14c85c70a2501464418001002305c403792731a8213340ad8250800f00040288011083e0b6c1178007009b05ac9394007800e2cfc0008051002209ec5ad83a72a1a02fc53c8bf300720132008c00700a2000406680dd002202f4af6401181ba033402880110001033653c800717e62cfc5ba8e99145e349c8d2804d81a22f22003c051000229e406e804d04f6543416d83a901da089c11780cd02b205ac7668125000e06142b7911b0a9a293cb3840cd80a20374026950d01da295400082db045e089c1d4832914f2107c3e7871924e63c642138547031502f62078a550662026c0b68aaf1b261b6c84a80bd02ee1ce4802404d94f2037402880011106011c00880eb243255944328b9d165e28bc51a8a371a4e40346e58b4b16ca033453987190e5222240e58b950fd207dc2c58edd0372074416482768023011c3e783b101be1f3c0cc8719009a02cc939816b02f605bcb87822b2a6e133c00880e38f5258ccab385770cbe036a059cd41084211ec059815b06fe5dbc14e40e18e3203841d887cf205249cc6a0842108ca37c429f88c481c3103c21e811281bf3a6c065880f0355037602880010f9e1c64037847501b22abc44180b302e2120206cc7cf23ae00d426680e11a820354633810b24e5014606c805114f22e3459f839f10ca28b468f8d47187e28bc6ec8d27179200040538b7500f22d6c44181e901722e8c0d88c04814f03341c1975f07f2029a06cc05101a3078caf640b982ae06543d180d080a302e420f8a7901fe01448a18865145a347c00087cf24e6220c0f4816b026e08bc25296171f6a344c0248037027606ca068c049003102e602880ff14f2486400087cf1106450c4328a2f1bb203440b5816f01ae2d2c5be8a351916349c05c829b2bd5035e38c80df02ca01a2068d273034e0fe44ad40b9a43202844ad956516ca2cbc1fc8f59019a029e93982050c8a1e848eb40a1834e05ec03940518002014403cc1e71f6a107ca57822d00de063ca09405194f201440028865028a28b2037c7cf02060352028c02f000201440378079040a08ac0028865145e3764000834307f20226939888302d501e600080d50e321f3c53c91d7009254dcb1987a90aee15d444185ff02ae029a028c7cf0ef606740cd8103243e0814028806f910a220c0338b6480a300144328a2f1bb20f1c1a383f924e619142a8806f02f61a6c7ae811b175500060288001110a012c5d1407781960352028c00100ee0b6c194808900a2034c04d95d080a301dc028808900020b6c10f80792ba1014600082db2a1a0ca420f8a790b1a130c61d911900a2034c03682230862151c781406d81a60364119872500da1ebc0c5815c80a3107c000858d223203440284089910a000403b82db040a543405f8329083e0224069809b1de21ecc44188a502e205bc0cb8b96813710f4571408985b6081420f969711063bc43d981d280f310f406080dc80ef01dcae8804b000101de44280ff000200bc0258b65172e29cc05c4071a8c6097c0d2885b01c23a749f280331aa20c5424c900928b1011e207843d14aa0cc486691e915c60af403880468097103c21e8a55066243348f48ae3057a01c4441804782e605b40ba8159000630ec03787250f5215dc0e2403390b61c7c0714017887a103c86680f109460352000c001002e5742013c3bf083e53b407380ef010603540198fb52176034c0098f750fae1ebc38992ea8003000401383bf083e005c2cd8885172e2e543cd8c7913a900ce82b80d50786050a013ca79002e00144318a2f1ba6381499a8027146a38cc6938889110a2d940ec8b96804f166c00bc01717fa000401380c1264a2edc5e482050f35009e00b8bfd15260f4c444800516ea220c033915b16b628bc10a8026802f000402580170066012c000915b146a322c441805b00e6043a019c001009600cc00b80048067012c1e980011112218c5178dd31bb2005c70280331692053c5b14017881e3e7404c93251876034c0c081311c22097400b8883008e37aa019ca790002012c99a8863146e27e45178dd91a4e374c1e981231112381444181db00b601cc0f289cb0112028494b8033042e01dc03c86a5022d022604d8b468067218c5168d1b146a322c5178dd91a4e374c44480a1252e085410b8b590fd600cc63d818d086e22ca039cc3b0e3e1b6c06b816f01be01ba02dc40f0369012e4418066805f29e499a4001800257b400081b70112450c53c8863145a347c000802f0366450c4318a35191622145a5888300960a6cb9b404b82ae1c7c42e80130e2500be8a1888922b648645178b9f14e62d9463780279ba63764050400183c6000444181e8800302240f1802f02fa29e404481e310c228bc6ec81ed0d42000403994d1177e2d440848b34800329e404481e310c228bc6ec81ed228628dc6e580011a4e0f4c44481f1004e2cec5b88b571d0a3d64165804a804f02244308a2f1bb2450c51b8dcb0002374c1e9888903e607c40be8a790112078c4308a2f1bb207b434d808b228628dc6e580011a4e374c1e9802700b507c60be8a790112078c4308a2f1bb207b434d808b169e009c92d8f4b178d05f604481e310c228bc6ec888303d205f45fe8b8d16b62f245ba8109167d) (ReplayFast.packedGroup 6 0x118c0c884ad104247ec14040218002007c00c8a7918222f3c0088729000e2fe43239003095a00848ef8719006e1d1a010c41f17f22f3c5b081a9017e218451b89f90c8e08245c9839d145a347c61f8a351c6640345178d270e522a7c3a8811d17be07345de858b02423d5437786950d3a060c0108123027900865de8b4500920114966401f800200645e78011000e107c53c8bf9295e0ef405f8861035228d451b8e3313f2008200cc01108ea001a008c007083e29e400080112a1a02fc00c8bcf10c228bc69380250f66381c452401985b60ea4a86841f098603a40418c3b2232402416982d91bd602da008ca79000200645e78b9300222d841ce8863145e30440038bf90d6a2ef42c58463168a026432289668033000453c8007083e007c06a8001000e00640138b44803300045c98a7917f200445b0839d10c628b468f8a7117be3bcc00380130e2619f2008c001000e107c53c8011005221845178d2700322f3c322817b02de04a405f86b50b7d00a620f801f82e2006645287b3004900460008a7917f200445e7864701e90046000800714f22fe400c801101a90066013800680232e4c5a280ab10c628b468f8a7117be003e20f83bd0ed203f4879814310ba11fc342868709e604a42e58018800f000453c800f002255ac0238011001e000453c956b0662026c5578b7b035a218c5178d27081e001c5fc801f179e191c8d29003168a12b41d9831d02821d340f08d92803f0044007800114f255ac198809b155e03640034011801e001c53c801f002201ea00fc001177a00046088a7917f22dec003800f003e302c4308a2f145a349c68f802917be00bc5a280359f1a00ce4438ba8805f46940378bce803f0ec474d8c1f147a1fa42ba8bbd030e1ecc0d5400f800a001c0008a790f9e1c6400f956b10c6034436d8a2f0c8a349c0078bcf0b7212b48eb8251155e151c6f5818b04ba42c2007c001182229e4002801f10c628dc4fc8a2d1a3e30fc51a900d000e55ac068800f02462e4c02e8bf8803f003c09180070f9e00045bd8b93000a29e45fc806f07922f3c4328a35146e38cc4fc801f00431f3c0cc80d114f20004037871917f230445de92350b161dec02180b324e619140b5817b1eaa5c3c34a95371ba2309c24e80db2ace197a00fc865146e27e45168c3f146a322c5178d2718222a7c0e380390c8e16e4063820903aa12b40ce8c0b177a162c25790010dde077412481ee801f001c38c87cf000a00045c98b7b14f22fe45a28e99145e28b46938dd91a3e029c5e7801100de29c4ab5808b1de6103c08090090d0a0adc0348deb04ba062405a8035189e0b6424340078002300c53c8bf9000e2f3c5bd800f1779005e4308a2d1a3e34145178dd32e32349c8b09297146e27e451a8c8b18ca400cb6584b70d460a82007c861146a38cc5178d271ba62a7c444808e800f005c003800114f2003c0aa80472ad603540388c67088e11142818032801f000453c8017004221845168d1f17be001c5fc801f13fe1364079800f24e255aa007c00f01a9005e0008b7b168a01ac0008a7917f2001c6018c11002e55ac03b802f02e2018c0a3402f96f62d1474c8a3713f228b468f8a35191640345178dd91ba60e9454f826f00ee01645ef80fb003e27fc26c80f3001e302c7f68ce909ca015a007d42f1aa2049c0d2400794f20004601802f000e2f3c5bd80ad146a38cc5178d271ba62fe454f8889011e2ef2003c0af000230445bd8a79015a28b461f8a351c6628bc6ec800517f200840ed956b04de0f240b8815517262a7c5de80d50b16003c6a088a522321ecc0bf81e101ca068c00394b7097627bc0a640af800229e40568a2f1a4e2fe40578bcf23a22ef2057c123000229e40568a3713f228b468f8c3f146a40345c9800517f2304402ec02117be1b240958a9f177a04b42c58029251e36d48dd830505920d82017c00118062dec53c80ad145e37645c98b45005e01745b0956b0212076c5e7405d80022d145bd805d00d72f3c35a960680bb000453c802f22fa05c40aa806701aa051c38f800f00c6350405d88a5223205842f5885d067602bc4088908805f00045a28b7b14f202b451b89f9145a347c61f8a35201a28bc6ec8d27000a2e4c5fc8a71234a2f7c5e7802f2ad600fe2d0801301aa054438f805c805f00045ef8a7917f230441378c0300b2168454f8bbd01aa162c3a8871f02ce217400387b30f72057c01786451eaa0754104806b060a4202017c0d50e3e229401f928d2be60912003c58b030e20841798f5f052d0006003802f077e107c000927308ea19144308a2f1a4e220c068816b0e7608bc2568369017e16fc07b405188ea107c93987190f9e382c7d9822d1cce216c7da907523ae54dc2648c272c66062cab38577205a036a017c001110600bc06895ec805f00bc06680511106001c0008a7901ba486405e8b9701ae218206ec05114f20334441800100f71f3c38c80d101be066403d816b02f62264b87831f2d1a54dc6e8815901c501ee3e7819901be034438c927301c23504210842308ca056c03d8f192c66559c7cb811903250336441800101a257b4000888301a20014028800714f2033490c9565189a218c06bca3713f2034438c812303962e5491a8107006e2e6440887630a06055c08840d18f9e069c0b5816f01ad03361e480670f9e)) (q (ReplayFast.packedGroup 5 0x103c2a38080805f000420f80c48023000400a8011001e0096000803100be01d403280d5008229e404880c907ad004600880248033000400c400f801e239401a8037005d00e647280378f0a23d201ac8e5083e163c6aa402f801e239482b802f14f2003c03f8055006e00e45fc8c03177a2f3c8e88d27145e219c01a80048073003c0178883006f052c4728198805f003c03f802f014a2dec5e786b52c0e2d12017c00f004723943e48168803706643f08e0102d63962007c0010036107c0628a79001e014403c400f8036008c06a922b0196003a011c001003629e40488041005e000400a803100ea107c06280a50fd60ef4032802326821ecc01b83291c1100de20f88a5077a220c0b5831f045208e2017c0010036107c06280a51106021a00dca79003600a6014802d800200ae05280a311060342014c0290002029402580a28053000401e80250126005410a80a5012201d40468889000a01f40519219007e01040148031048e096c6fb8a0b1422284c6e98dd913f22664b8c8109068e32041ba80cf0b6e22bc53a40298002029405188830141009e06881ae804b000405280199106019c0d7401791060292000c00701860002003c001002e006400388cf003f00dc47a40178002001c54e8017000a21945178dd9000a018402788cf19da1be41fc90c28037233c01040198002001c467880d0341001e00c801b0002001c7e688cf089222fc2bb804f035a0074127905522de2bfc054813f10ce28b468f802b110e067a00dc001013e001a001c10d26ea233c00e880d0e3e49a400d8ea50005006600088cf000e112400b8537025e29648de891b0b86123cbbd4017919e0ec42248fcd117e15dc82a8aff116a40a488d81bb02660e2c75e848b02921ebc2a38d40800f001c00088cf003a008453c80a91545001e003801914f20014000801f10c628bc51a8a2d146e374c6458c3f13f22a1c002804f119e007401080a91886005c4438b9e802f349c8d286471ba6457c04e80251706005c5c540258c8e082490491a5252e07540128e2705460412012c1ef06c231ec1fd8ba080432bec78d8a510afd007e000933b003900660008011821a00b49ba8451119e203438f80a924d2000c2b981791291001e8b7800194f200045fc8007083e004400c8bcf003e543416d80bf045e06a4026401f803e00440038021004a03440ef40258042000400c8861145e349c0088007004a0efc20f927302d61cec11784ad037e0da2012c0110e2e0084000801f16c22e4c1ce801914f230444308a2d1a3e28bc6938bcf000e2fe454f8b4501722f7c5698f2102c61a7c5de8861146a38cc4b9858b008a) (q (ReplayFast.packedGroup 4 0x3401882471daa37dc07c8435086e282c27382ff03ad00160038013000e3624003801b000e002c99d8011000a003c444888318062a7c5bd8b61179e218c10a8647145e35240118dd31bb212fc1e9821d0e5d004e472800f19da006453f40118022002c00980950047220c0194013803600460008013005e029400882db045e107c0444013802200040078013119e014c06280199da23502009c02d002300040078093002a0044017803d042a3f344678449117e15dc00e8091001e024c57f916f1e2204fc020803b0c8e0e846974011800202940088329001e0b6c069809b035d004600080110052017a008c5db0002003c0518331002a024403a804700260194012858b0e3e327402090d30385003e008803914f2008c008800f0032002c5ef40198022008c00c800f1b12002c0588bcf18062fe460586470256047a00cc01900460044472801d039e07ac5c98005003a00446c48bcf11ca073c5bd8bf9153e0294058806703ea2ea443382eb145a093421682f08033008c0088035064a239402a8d89026a002c00c8bcf16f62fe44008647088e04540e040358022006e472801a8047008c008401994f21f2400c832511ca21442b293bf1fc621643938f3f0272108416040198762103c21e8e42802300040088019014a014c0de80c51a82) (ReplayFast.packedGroup 3 0x48a79000600140038d890002029406081ae800f3624017400580060014003800b014a009c00180070016001400b400b883e3f840174007800a000c20f80c5014a06bc001800f0656001c0e481a703d222540b5817b077e4c94111806d1c91001e0018005083e031400b4005800604d40004003800a000c00388cf012d001e00280a50006078c0514003800a004400780070016233c02a8003003d002e00380050055001e0028007003a233c01080a902a5001e0028015008200f4048800f0126004403e808d014a0154014807500be032405180850076220c02d8c3b00e6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h64 h96 h100 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u117 Z2836 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z837 65),Z3778,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1499,Z4151,Z1499,Z1499⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z303 71),(R u61 (R u57 Z3112 57) 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z977 u52 52),Z3920,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1631 96),Z2369⟩,⟨⟨Z493,Z3325,Z493,Z493⟩,⟨(R u71 Z1152 71),Z3993,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,Z2473⟩,⟨⟨(R u6 Z641 6),Z3551,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1354,Z4066,Z1354,Z1354⟩,Z2017,Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2869,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3827,Z875,Z875⟩,(R u96 Z1522 96),Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z3938,Z1000,Z1000⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z526,Z3378,Z526,Z526⟩,⟨Z1202,Z4011,Z1202,Z1202⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z679 70),Z3603,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,Z4084,Z1389,Z1389⟩,(R u121 Z2093 121),(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3874,Z902,Z902⟩,(R u96 Z1563 96),(R Z2327 u125 125)⟩,⟨⟨Z424,(R (R Z3260 u123 123) u125 125),Z424,Z424⟩,⟨(R Z1051 u69 69),Z3957,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1715,Z2418⟩,⟨⟨Z563,Z3424,Z563,Z563⟩,⟨Z1286,Z4029,Z1286,Z1286⟩,Z1926,Z2580⟩,⟨⟨(R u71 Z727 71),Z3658,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1414 96),Z4114,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2144,Z2771⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z935,Z3902,Z935,Z935⟩,(R u96 Z1615 96),Z2348⟩,⟨⟨Z457,(R u96 Z3303 96),Z457,Z457⟩,⟨(R u70 Z1102 70),Z3975,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2439⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1317 u122 122),Z4047,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1977 7),Z2624⟩,⟨⟨(R u96 Z777 96),Z3722,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1459,Z4132,Z1459,Z1459⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3784,Z849,Z849⟩,⟨(R u96 Z1508 96),Z4156,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2255⟩,⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z982,Z3924,Z982,Z982⟩,(R u96 Z1635 96),Z2376⟩,⟨⟨Z501,Z3333,Z501,Z501⟩,⟨Z1158,Z3997,Z1158,Z1158⟩,(R (R Z1820 u44 44) u52 52),Z2479⟩,⟨⟨(R u6 Z650 6),Z3568,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1370 u123 123),Z4070,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2025,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2882 u52 52),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3831,Z882,Z882⟩,Z1532,Z2304⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3211,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1004,Z3943,Z1004,Z1004⟩,(R u65 Z1685 65),Z2393⟩,⟨⟨Z532,Z3385,Z532,Z532⟩,⟨(R u121 Z1246 121),Z4015,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u117 Z1890 117),Z2541⟩,⟨⟨(R u7 Z694 7),Z3629,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1402 96),Z4089,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u121 Z2102 121),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨Z163,Z2904,Z163,Z163⟩,⟨Z911,Z3878,Z911,Z911⟩,(R u96 Z1567 96),Z2331⟩,⟨⟨Z433,Z3291,Z433,Z433⟩,⟨(R u6 Z1073 6),Z3961,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2422⟩,⟨⟨Z569,Z3434,Z569,Z569⟩,⟨(R (R Z1294 u25 25) u58 58),Z4033,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1941 70),(R Z2589 u122 122)⟩,⟨⟨Z735,Z3675,Z735,Z735⟩,⟨(R u96 Z1418 96),Z4119,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2154,(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z945,Z3906,Z945,Z945⟩,(R u96 Z1619 96),Z2356⟩,⟨⟨Z466,Z3307,Z466,Z466⟩,⟨(R u7 Z1116 7),Z3979,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1768,(R Z2457 u44 44)⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4052,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1993 71),Z2632⟩,⟨⟨Z787,Z3745,Z787,Z787⟩,⟨Z1466,Z4137,Z1466,Z1466⟩,Z2200,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2845 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3791,Z856,Z856⟩,⟨Z1512,Z4164,Z1512,Z1512⟩,Z2262⟩,⟨⟨Z315,Z3178,Z315,Z315⟩,⟨Z987,Z3928,Z987,Z987⟩,(R u96 Z1639 96),Z2380⟩,⟨⟨Z507,Z3341,Z507,Z507⟩,⟨(R Z1184 u32 32),Z4001,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R Z1824 u44 44) u52 52),Z2485⟩,⟨⟨(R u70 Z664 70),Z3574,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1374 u123 123),Z4075,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2040,(R Z2698 u100 100)⟩⟩,⟨⟨⟨Z88,Z2887,Z88,Z88⟩,⟨Z892,Z3860,Z892,Z892⟩,Z1549,Z2311⟩,⟨⟨(R u65 Z403 65),Z3231,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u117 Z1034 117),Z3947,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1696,Z2409⟩,⟨⟨(R Z551 u44 44),Z3401,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1255 121),(R Z4020 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1905,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 Z704 7),Z3641,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u96 Z1406 96),(R Z4105 u100 100),(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u121 Z2109 121),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2909,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3884,Z921,Z921⟩,Z1572,Z2335⟩,⟨⟨Z442,Z3295,Z442,Z442⟩,⟨(R u70 Z1086 70),Z3965,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u100 100),Z2429⟩,⟨⟨Z576,Z3443,Z576,Z576⟩,⟨Z1298,Z4038,Z1298,Z1298⟩,(R u70 Z1949 70),Z2594⟩,⟨⟨Z752,Z3710,Z752,Z752⟩,⟨Z1425,Z4123,Z1425,Z1425⟩,(R Z2164 u122 122),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3098,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z952,Z3910,Z952,Z952⟩,(R u96 Z1623 96),Z2360⟩,⟨⟨Z472,Z3311,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3983,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2462⟩,⟨⟨Z619,Z3510,Z619,Z619⟩,⟨(R (R Z1344 u25 25) u59 59),Z4056,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z2000 71),Z2643⟩,⟨⟨(R u65 Z821 65),Z3758,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1477 u125 125),Z4141,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2207,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3823,Z866,Z866⟩,Z1517,(R Z2271 u100 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3200,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z993,Z3934,Z993,Z993⟩,(R u65 Z1670 65),Z2384⟩,⟨⟨Z519,Z3372,Z519,Z519⟩,⟨(R u96 Z1194 96),Z4007,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R (R Z1878 u5 5) u53 53),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u70 Z673 70),Z3579,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1379,Z4080,Z1379,Z1379⟩,(R Z2060 u100 100),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2891,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3864,Z897,Z897⟩,(R Z1555 u32 32),Z2320⟩,⟨⟨(R u65 Z411 65),Z3247,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1041,Z3951,Z1041,Z1041⟩,Z1704,Z2413⟩,⟨⟨Z556,Z3412,Z556,Z556⟩,⟨(R u121 Z1261 121),Z4024,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1921 6),Z2570⟩,⟨⟨(R u71 Z720 71),Z3652,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1410,(R Z4110 u100 100),Z1410,Z1410⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2766⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2943 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z928,Z3898,Z928,Z928⟩,Z1578,Z2342⟩,⟨⟨Z450,(R u96 Z3299 96),Z450,Z450⟩,⟨(R u70 Z1095 70),Z3971,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2433⟩,⟨⟨Z580,Z3472,Z580,Z580⟩,⟨Z1306,Z4042,Z1306,Z1306⟩,Z1958,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z769,Z3716,Z769,Z769⟩,⟨(R Z1449 u25 25),Z4128,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R Z2169 u122 122),Z2790⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3102 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z973 u52 52),(R Z3916 u100 100),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1627 96),Z2365⟩,⟨⟨Z480,Z3320,Z480,Z480⟩,⟨(R u71 Z1144 71),Z3987,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u100 100),Z2468⟩,⟨⟨(R Z628 u69 69),Z3524,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4061,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2005,Z2675⟩,⟨⟨(R u65 Z830 65),Z3762,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1481,Z4146,Z1481,Z1481⟩,(R Z2217 u123 123),(R Z2832 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3780,Z840,Z840⟩,⟨Z1500,Z4152,Z1500,Z1500⟩,Z2250⟩,⟨⟨(R u71 Z308 71),(R u61 (R u57 Z3117 57) 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z3921,Z978,Z978⟩,(R u96 Z1632 96),Z2371⟩,⟨⟨Z495,Z3327,Z495,Z495⟩,⟨(R u71 Z1153 71),Z3994,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2474⟩,⟨⟨(R u6 Z644 6),Z3563,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1360,Z4067,Z1360,Z1360⟩,Z2019,Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3828,Z876,Z876⟩,(R u96 Z1523 96),(R u61 Z2279 61)⟩,⟨⟨Z368,(R Z3208 u125 125),Z368,Z368⟩,⟨Z1001,Z3940,Z1001,Z1001⟩,(R u65 Z1681 65),Z2389⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨(R u96 Z1204 96),Z4012,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u117 Z1884 117),(R u121 Z2529 121)⟩,⟨⟨Z682,Z3610,Z682,Z682⟩,⟨Z1390,Z4086,Z1390,Z1390⟩,(R u121 Z2096 121),(R u117 Z2739 117)⟩⟩,⟨⟨⟨Z141,Z2898,Z141,Z141⟩,⟨Z903,Z3875,Z903,Z903⟩,(R u96 Z1564 96),(R Z2328 u125 125)⟩,⟨⟨Z425,(R Z3261 u125 125),Z425,Z425⟩,⟨Z1057,Z3958,Z1057,Z1057⟩,Z1716,Z2419⟩,⟨⟨Z564,Z3425,Z564,Z564⟩,⟨(R (R Z1291 u25 25) u58 58),Z4030,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1935 70),Z2583⟩,⟨⟨(R u71 Z729 71),Z3660,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z4115,Z1415,Z1415⟩,Z2145,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z937,Z3903,Z937,Z937⟩,(R u96 Z1616 96),Z2351⟩,⟨⟨Z459,Z3304,Z459,Z459⟩,⟨(R u70 Z1103 70),Z3976,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,Z2444⟩,⟨⟨(R Z604 u5 5),Z3491,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1318 u122 122),Z4048,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1978 7),Z2626⟩,⟨⟨Z778,Z3724,Z778,Z778⟩,⟨Z1460,Z4133,Z1460,Z1460⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3786,Z850,Z850⟩,⟨(R u96 Z1509 96),Z4157,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2256⟩,⟨⟨(R u71 Z312 71),(R u61 Z3166 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z983,Z3925,Z983,Z983⟩,(R u96 Z1636 96),Z2377⟩,⟨⟨Z503,Z3335,Z503,Z503⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,(R Z1821 u44 44),Z2482⟩,⟨⟨(R u6 Z651 6),Z3569,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1371 u123 123),Z4071,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2028,(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2884 u52 52) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3854,Z884,Z884⟩,Z1534,Z2306⟩,⟨⟨(R u65 Z396 65),(R u61 Z3225 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3944,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1687,Z2394⟩,⟨⟨Z538,Z3386,Z538,Z538⟩,⟨(R u121 Z1249 121),Z4016,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u117 Z1892 117),Z2560⟩,⟨⟨(R u7 Z695 7),Z3632,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1403,(R Z4102 u100 100),Z1403,Z1403⟩,(R u121 Z2104 121),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨Z164,Z2906,Z164,Z164⟩,⟨Z913,Z3880,Z913,Z913⟩,(R u96 Z1569 96),Z2332⟩,⟨⟨Z434,Z3292,Z434,Z434⟩,⟨(R u6 Z1074 6),Z3962,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2424⟩,⟨⟨Z571,Z3437,Z571,Z571⟩,⟨(R Z1295 u58 58),Z4034,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),(R Z2591 u122 122)⟩,⟨⟨Z739,Z3696,Z739,Z739⟩,⟨(R u96 Z1419 96),Z4120,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2156,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3095,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z947,Z3907,Z947,Z947⟩,(R u96 Z1620 96),Z2357⟩,⟨⟨Z468,(R u96 Z3308 96),Z468,Z468⟩,⟨(R u7 Z1118 7),Z3980,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,⟨Z1322,Z4053,Z1322,Z1322⟩,(R u71 Z1994 71),Z2639⟩,⟨⟨Z792,Z3746,Z792,Z792⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,Z2201,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2846 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3792,Z858,Z858⟩,⟨Z1513,Z4165,Z1513,Z1513⟩,Z2265⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z989,Z3931,Z989,Z989⟩,Z1640,Z2381⟩,⟨⟨Z510,Z3351,Z510,Z510⟩,⟨(R Z1187 u32 32),Z4002,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R Z1825 u44 44) u52 52),Z2486⟩,⟨⟨(R u70 Z667 70),Z3575,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4076,Z1375,Z1375⟩,Z2045,(R Z2699 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2888,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3861,Z894,Z894⟩,Z1550,Z2313⟩,⟨⟨(R u65 Z405 65),(R (R Z3236 u59 59) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z3948,Z1035,Z1035⟩,Z1698,Z2410⟩,⟨⟨(R Z552 u44 44),Z3403,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1257 121),Z4021,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1909 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u7 Z706 7),Z3642,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1407 96),(R Z4106 u100 100),(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2112,Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2910,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3895,Z924,Z924⟩,Z1573,Z2336⟩,⟨⟨Z443,Z3296,Z443,Z443⟩,⟨(R u70 Z1089 70),Z3966,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u100 100),Z2430⟩,⟨⟨Z577,Z3469,Z577,Z577⟩,⟨Z1300,Z4039,Z1300,Z1300⟩,(R u70 Z1950 70),Z2613⟩,⟨⟨(R Z760 u32 32),Z3712,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1428,Z4124,Z1428,Z1428⟩,(R Z2166 u122 122),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3099 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z954,Z3911,Z954,Z954⟩,(R u96 Z1624 96),Z2361⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,⟨(R u7 Z1130 7),Z3984,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2464⟩,⟨⟨Z622,Z3512,Z622,Z622⟩,⟨(R (R Z1345 u25 25) u59 59),Z4057,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z2002 71),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3759,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1478 u125 125),Z4143,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2209,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2857,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3824,Z868,Z868⟩,(R u96 Z1518 96),(R Z2273 u100 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3204,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z995,Z3935,Z995,Z995⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨Z521,Z3373,Z521,Z521⟩,⟨Z1196,Z4008,Z1196,Z1196⟩,Z1879,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z674 70),Z3591,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1383,Z4081,Z1383,Z1383⟩,Z2061,(R u117 Z2732 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2892,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3866,Z898,Z898⟩,(R Z1558 u32 32),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3257,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u117 Z1043 117),Z3952,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1705,Z2414⟩,⟨⟨Z557,Z3413,Z557,Z557⟩,⟨Z1263,Z4025,Z1263,Z1263⟩,(R u6 Z1923 6),Z2571⟩,⟨⟨(R u71 Z721 71),Z3653,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1411,(R Z4111 u100 100),Z1411,Z1411⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2767⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2944 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z929,Z3899,Z929,Z929⟩,Z1579,Z2343⟩,⟨⟨Z451,(R u96 Z3300 96),Z451,Z451⟩,⟨(R u70 Z1097 70),Z3972,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2434⟩,⟨⟨Z586,Z3477,Z586,Z586⟩,⟨Z1307,Z4044,Z1307,Z1307⟩,(R u7 Z1965 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u96 Z771 96),Z3718,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1455,Z4129,Z1455,Z1455⟩,Z2170,Z2791⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3104 u122 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z974 u52 52),Z3917,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1628 96),Z2366⟩,⟨⟨Z481,Z3321,Z481,Z481⟩,⟨(R u71 Z1146 71),Z3988,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u100 100),Z2470⟩,⟨⟨(R Z630 u69 69),Z3545,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1349,Z4062,Z1349,Z1349⟩,Z2011,Z2677⟩,⟨⟨(R u65 Z832 65),Z3763,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1486,Z4147,Z1486,Z1486⟩,(R Z2219 u123 123),(R u117 Z2833 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3782,Z845,Z845⟩,⟨(R Z1502 u32 32),Z4154,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2252⟩,⟨⟨(R u71 Z309 71),(R u61 (R u57 Z3118 57) 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z3922,Z979,Z979⟩,(R u96 Z1633 96),Z2372⟩,⟨⟨Z496,Z3328,Z496,Z496⟩,⟨(R u71 Z1155 71),Z3995,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,Z2476⟩,⟨⟨(R u6 Z647 6),Z3564,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1362,Z4068,Z1362,Z1362⟩,Z2022,Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2880 u52 52) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3829,Z878,Z878⟩,Z1525,(R Z2298 u41 41)⟩,⟨⟨(R u1 Z370 1),(R (R Z3209 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z3941,Z1002,Z1002⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,⟨(R u96 Z1207 96),Z4013,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u117 Z1886 117),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,⟨Z1391,Z4087,Z1391,Z1391⟩,(R u121 Z2098 121),(R u117 Z2742 117)⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z905,Z3876,Z905,Z905⟩,(R u96 Z1565 96),Z2329⟩,⟨⟨Z428,(R Z3262 u123 123),Z428,Z428⟩,⟨(R u6 Z1069 6),Z3959,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1718,Z2420⟩,⟨⟨Z566,Z3427,Z566,Z566⟩,⟨(R (R Z1292 u25 25) u58 58),Z4031,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1938 70),Z2586⟩,⟨⟨(R u71 Z730 71),Z3665,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4116,Z1416,Z1416⟩,Z2148,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z939,Z3904,Z939,Z939⟩,(R u96 Z1617 96),Z2352⟩,⟨⟨Z460,(R u96 Z3305 96),Z460,Z460⟩,⟨Z1105,Z3977,Z1105,Z1105⟩,Z1760,Z2450⟩,⟨⟨Z609,Z3495,Z609,Z609⟩,⟨(R Z1319 u122 122),Z4049,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1988 71),Z2627⟩,⟨⟨(R u96 Z781 96),Z3733,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1462,Z4134,Z1462,Z1462⟩,(R (R Z2195 u44 44) u59 59),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2843 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z852,Z3787,Z852,Z852⟩,⟨(R u96 Z1510 96),Z4162,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2259⟩,⟨⟨(R u71 Z313 71),(R u61 Z3167 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z984,Z3926,Z984,Z984⟩,(R u96 Z1637 96),Z2378⟩,⟨⟨Z504,Z3337,Z504,Z504⟩,⟨Z1170,Z3999,Z1170,Z1170⟩,(R Z1822 u52 52),Z2483⟩,⟨⟨(R u6 Z653 6),Z3570,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1372 u123 123),Z4073,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2033,(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2885 u52 52) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3858,Z886,Z886⟩,Z1545,Z2307⟩,⟨⟨(R u65 Z399 65),(R u61 Z3226 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1031,Z3945,Z1031,Z1031⟩,Z1693,Z2395⟩,⟨⟨Z544,Z3388,Z544,Z544⟩,⟨(R u121 Z1251 121),Z4017,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u117 Z1895 117),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1404,(R Z4103 u100 100),Z1404,Z1404⟩,(R u121 Z2106 121),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2907,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z916,Z3881,Z916,Z916⟩,(R u96 Z1570 96),Z2333⟩,⟨⟨Z437,Z3293,Z437,Z437⟩,⟨(R u6 Z1076 6),Z3963,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2425⟩,⟨⟨Z574,Z3439,Z574,Z574⟩,⟨Z1296,(R Z4036 u100 100),Z1296,Z1296⟩,(R u70 Z1946 70),(R Z2592 u122 122)⟩,⟨⟨Z743,Z3707,Z743,Z743⟩,⟨(R u96 Z1420 96),Z4121,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2158,(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3096,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z950,Z3908,Z950,Z950⟩,(R u96 Z1621 96),Z2358⟩,⟨⟨Z469,(R u96 Z3309 96),Z469,Z469⟩,⟨(R u7 Z1120 7),Z3981,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1772,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z616,Z3508,Z616,Z616⟩,⟨Z1327,Z4054,Z1327,Z1327⟩,(R u71 Z1997 71),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3749,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1471,Z4139,Z1471,Z1471⟩,Z2203,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2847 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3816,Z860,Z860⟩,⟨Z1514,Z4166,Z1514,Z1514⟩,Z2268⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3198,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z990,Z3932,Z990,Z990⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z513,Z3352,Z513,Z513⟩,⟨Z1190,Z4003,Z1190,Z1190⟩,Z1852,Z2487⟩,⟨⟨(R u70 Z668 70),Z3577,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1377,(R Z4078 u100 100),Z1377,Z1377⟩,Z2051,(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2889,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3862,Z895,Z895⟩,Z1552,Z2315⟩,⟨⟨(R u65 Z408 65),Z3245,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u117 Z1037 117),Z3949,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1699,Z2411⟩,⟨⟨(R Z553 u44 44),Z3408,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1258 121),Z4022,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1918 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1408 96),(R Z4107 u100 100),(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2117,Z2764⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2911,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3896,Z925,Z925⟩,Z1575,Z2340⟩,⟨⟨Z446,(R u96 Z3297 96),Z446,Z446⟩,⟨(R u70 Z1091 70),Z3967,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2431⟩,⟨⟨Z578,Z3470,Z578,Z578⟩,⟨Z1301,Z4040,Z1301,Z1301⟩,(R u70 Z1951 70),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z766,Z3713,Z766,Z766⟩,⟨(R u61 Z1432 61),Z4125,(R u61 Z1432 61),(R u61 Z1432 61)⟩,(R Z2167 u122 122),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3100 u122 122) u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z3912,Z957,Z957⟩,(R u96 Z1625 96),Z2362⟩,⟨⟨Z477,Z3318,Z477,Z477⟩,⟨(R u71 Z1139 71),Z3985,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2465⟩,⟨⟨Z625,Z3514,Z625,Z625⟩,⟨(R (R Z1346 u25 25) u59 59),Z4059,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z2003 71),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3760,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1479 u125 125),Z4144,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2211,Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3825,Z872,Z872⟩,(R u96 Z1519 96),(R Z2274 u100 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z3936,Z998,Z998⟩,(R u65 Z1675 65),Z2386⟩,⟨⟨Z522,Z3375,Z522,Z522⟩,⟨(R u96 Z1198 96),Z4009,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z676 70),Z3598,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1384,Z4082,Z1384,Z1384⟩,(R Z2062 u100 100),(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2894,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z3868,Z899,Z899⟩,(R u96 Z1561 96),(R Z2325 u125 125)⟩,⟨⟨Z417,(R (R Z3258 u123 123) u125 125),Z417,Z417⟩,⟨(R u117 Z1045 117),(R Z3955 u100 100),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1707,Z2415⟩,⟨⟨Z560,Z3415,Z560,Z560⟩,⟨Z1269,Z4026,Z1269,Z1269⟩,(R u6 Z1924 6),Z2573⟩,⟨⟨(R u71 Z723 71),Z3654,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1412 96),(R Z4112 u100 100),(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2768⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3900,Z931,Z931⟩,Z1586,Z2345⟩,⟨⟨Z453,Z3301,Z453,Z453⟩,⟨(R u70 Z1099 70),Z3973,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2435⟩,⟨⟨Z590,Z3479,Z590,Z590⟩,⟨Z1312,Z4045,Z1312,Z1312⟩,(R u7 Z1967 7),Z2621⟩,⟨⟨Z772,Z3719,Z772,Z772⟩,⟨Z1456,Z4130,Z1456,Z1456⟩,Z2188,Z2792⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u61 (R u57 Z3106 57) 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z975 u52 52),Z3918,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1629 96),Z2367⟩,⟨⟨Z484,Z3322,Z484,Z484⟩,⟨(R u71 Z1148 71),(R Z3991 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1797 u100 100),Z2471⟩,⟨⟨(R Z632 u69 69),Z3546,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1350,Z4063,Z1350,Z1350⟩,Z2013,Z2678⟩,⟨⟨(R u65 Z834 65),Z3775,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1487,Z4149,Z1487,Z1487⟩,(R Z2220 u123 123),(R u117 Z2834 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3783,Z847,Z847⟩,⟨(R Z1505 u32 32),Z4155,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2253⟩,⟨⟨(R u71 Z310 71),(R u61 (R u57 Z3124 57) 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z3923,Z981,Z981⟩,(R u96 Z1634 96),Z2374⟩,⟨⟨Z500,Z3331,Z500,Z500⟩,⟨(R u71 Z1156 71),Z3996,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1812,Z2477⟩,⟨⟨(R u6 Z648 6),Z3566,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,Z4069,Z1365,Z1365⟩,Z2023,Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2881 u52 52) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3830,Z880,Z880⟩,Z1526,Z2303⟩,⟨⟨(R u1 Z379 1),(R Z3210 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3942,Z1003,Z1003⟩,(R u65 Z1684 65),Z2392⟩,⟨⟨Z529,Z3384,Z529,Z529⟩,⟨Z1212,Z4014,Z1212,Z1212⟩,Z1889,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u7 Z691 7),Z3620,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1395,Z4088,Z1395,Z1395⟩,(R u121 Z2100 121),(R u117 Z2745 117)⟩⟩,⟨⟨⟨Z162,Z2903,Z162,Z162⟩,⟨Z907,Z3877,Z907,Z907⟩,(R u96 Z1566 96),Z2330⟩,⟨⟨Z431,(R (R Z3263 u123 123) u125 125),Z431,Z431⟩,⟨(R u6 Z1071 6),Z3960,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2421⟩,⟨⟨Z568,Z3432,Z568,Z568⟩,⟨(R (R Z1293 u25 25) u58 58),Z4032,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1940 70),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3670,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,Z4117,Z1417,Z1417⟩,Z2150,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z942,Z3905,Z942,Z942⟩,(R u96 Z1618 96),Z2353⟩,⟨⟨Z463,(R u96 Z3306 96),Z463,Z463⟩,⟨Z1110,Z3978,Z1110,Z1110⟩,Z1763,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z610,Z3498,Z610,Z610⟩,⟨(R Z1320 u122 122),(R Z4051 u100 100),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1991 71),Z2630⟩,⟨⟨(R u96 Z784 96),Z3735,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1465,Z4136,Z1465,Z1465⟩,Z2198,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2844 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3789,Z854,Z854⟩,⟨(R u96 Z1511 96),Z4163,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2261⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u61 Z3168 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z986,Z3927,Z986,Z986⟩,(R u96 Z1638 96),Z2379⟩,⟨⟨Z506,Z3339,Z506,Z506⟩,⟨Z1176,Z4000,Z1176,Z1176⟩,(R (R Z1823 u44 44) u52 52),Z2484⟩,⟨⟨(R u70 Z661 70),Z3572,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1373 u123 123),Z4074,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2039,(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3859,Z889,Z889⟩,Z1547,Z2309⟩,⟨⟨(R u65 Z402 65),(R u61 Z3227 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1032,Z3946,Z1032,Z1032⟩,Z1695,Z2399⟩,⟨⟨(R Z550 u44 44),Z3390,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1252 121),Z4018,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1405,(R Z4104 u100 100),Z1405,Z1405⟩,(R u121 Z2107 121),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2908,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z919,Z3883,Z919,Z919⟩,Z1571,Z2334⟩,⟨⟨Z440,(R u96 Z3294 96),Z440,Z440⟩,⟨(R u6 Z1077 6),Z3964,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u100 100),Z2427⟩,⟨⟨Z575,Z3441,Z575,Z575⟩,⟨Z1297,Z4037,Z1297,Z1297⟩,(R u70 Z1947 70),(R Z2593 u122 122)⟩,⟨⟨Z746,Z3708,Z746,Z746⟩,⟨Z1421,Z4122,Z1421,Z1421⟩,Z2161,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3097,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z3909,Z951,Z951⟩,(R u96 Z1622 96),Z2359⟩,⟨⟨Z471,(R u96 Z3310 96),Z471,Z471⟩,⟨(R u7 Z1127 7),Z3982,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z618,Z3509,Z618,Z618⟩,⟨Z1339,Z4055,Z1339,Z1339⟩,(R u71 Z1999 71),(R Z2642 u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3756,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1476 u125 125),Z4140,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2205,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3817,Z863,Z863⟩,⟨Z1516,Z4167,Z1516,Z1516⟩,(R Z2270 u100 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3199,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z992,Z3933,Z992,Z992⟩,(R (R Z1661 u41 41) u49 49),Z2383⟩,⟨⟨Z516,Z3353,Z516,Z516⟩,⟨(R u96 Z1191 96),Z4004,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R (R Z1876 u5 5) u53 53),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z670 70),Z3578,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,Z4079,Z1378,Z1378⟩,(R Z2059 u100 100),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2890,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3863,Z896,Z896⟩,Z1553,Z2317⟩,⟨⟨(R u65 Z409 65),Z3246,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u117 Z1039 117),Z3950,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1701,Z2412⟩,⟨⟨Z554,Z3410,Z554,Z554⟩,⟨(R u121 Z1260 121),Z4023,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1920 6),Z2568⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1409,(R Z4109 u100 100),Z1409,Z1409⟩,Z2135,Z2765⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2942 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z926,Z3897,Z926,Z926⟩,Z1576,Z2341⟩,⟨⟨Z448,Z3298,Z448,Z448⟩,⟨(R u70 Z1093 70),Z3968,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u100 100),Z2432⟩,⟨⟨Z579,Z3471,Z579,Z579⟩,⟨Z1303,Z4041,Z1303,Z1303⟩,Z1952,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u96 Z768 96),Z3715,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u61 Z1437 61),Z4126,(R u61 Z1437 61),(R u61 Z1437 61)⟩,(R Z2168 u122 122),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3101 u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z963,(R Z3915 u100 100),Z963,Z963⟩,(R u96 Z1626 96),Z2363⟩,⟨⟨Z478,Z3319,Z478,Z478⟩,⟨(R u71 Z1142 71),Z3986,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1794 u100 100),Z2467⟩,⟨⟨(R Z627 u69 69),Z3515,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1347 u59 59),Z4060,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2004 71),Z2674⟩,⟨⟨(R u65 Z828 65),Z3761,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1480 u125 125),Z4145,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2214,(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2862,Z35,Z35⟩,⟨Z873,Z3826,Z873,Z873⟩,(R u96 Z1520 96),(R Z2275 u100 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z3937,Z999,Z999⟩,(R u65 Z1676 65),Z2387⟩,⟨⟨Z525,Z3376,Z525,Z525⟩,⟨(R u96 Z1200 96),Z4010,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u117 Z1881 117),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u70 Z677 70),Z3602,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1385,Z4083,Z1385,Z1385⟩,(R Z2063 u100 100),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3873,Z900,Z900⟩,(R u96 Z1562 96),(R Z2326 u125 125)⟩,⟨⟨Z421,(R (R Z3259 u123 123) u125 125),Z421,Z421⟩,⟨(R u117 Z1048 117),(R Z3956 u100 100),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1710,Z2416⟩,⟨⟨Z562,Z3417,Z562,Z562⟩,⟨Z1283,Z4028,Z1283,Z1283⟩,(R u6 Z1925 6),Z2579⟩,⟨⟨(R u71 Z726 71),Z3656,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1413 96),Z4113,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R Z2143 u44 44) u58 58),Z2770⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3052,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z933,Z3901,Z933,Z933⟩,(R u96 Z1614 96),Z2346⟩,⟨⟨Z454,Z3302,Z454,Z454⟩,⟨(R u70 Z1100 70),Z3974,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2437⟩,⟨⟨Z599,Z3483,Z599,Z599⟩,⟨Z1316,Z4046,Z1316,Z1316⟩,(R u7 Z1976 7),Z2623⟩,⟨⟨(R u96 Z775 96),Z3721,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1457,Z4131,Z1457,Z1457⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2793⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u61 (R u57 Z3111 57) 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z976 u52 52),Z3919,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1630 96),Z2368⟩,⟨⟨Z490,Z3323,Z490,Z490⟩,⟨(R u71 Z1150 71),(R Z3992 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2472⟩,⟨⟨Z633,Z3550,Z633,Z633⟩,⟨Z1353,(R Z4065 u100 100),Z1353,Z1353⟩,Z2016,Z2680⟩,⟨⟨(R u65 Z835 65),Z3776,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1488,Z4150,Z1488,Z1488⟩,(R Z2221 u123 123),(R u117 Z2835 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
