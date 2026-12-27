import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2473764 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080994218401956012) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 12886007872) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187765) (lf 14967054551)) (node (node (lf 1433745) (lf 1761463) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 128653061865496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171377) (lf 51133398294557)) (node (node (lf 84023517438318590189256710) (lf 3326221) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 117661971955796) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476048404616) (lf 53332690051153)) (node (node (lf 2214830101) (lf 3293529) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 13893198023) (lf 1908841))) (node (node (node (lf 873787397950718084) (lf 7449927727) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 94569074278532) (lf 16107233392) (lf 94569074278532) (lf 94569074278532)) (lf 7084401006900703232156) (lf 12691900407449987481624)) (node (node (lf 1450129) (lf 1153058409375531192) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 16643981352) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 48929945346069) (lf 3195163) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187603) (lf 138552827412566) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 123710025113761)) (node (node (lf 8117414157133615939732) (lf 1089553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 15101206733) (lf 136355549880550))) (node (node (node (lf 1368199) (lf 508967238281003056) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 12886089792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228341791) (lf 136903762026649)) (node (node (lf 1220629) (lf 141304224751841) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 105565330604086) (lf 15906250925) (lf 15906250925)) (lf 11953940561512599404548) (lf 9298154428528259072156)) (node (node (lf 7969714099905612644488) (lf 3195179) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 270246767524986916) (lf 16107044964) (lf 270246767524986916) (lf 270246767524986916)) (lf 5436448837) (lf 6913024035)) (node (node (lf 14966579351) (lf 14362001413) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 48933972369429) (lf 130857723322570))) (node (node (node (lf 1679493) (lf 132506789224625) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 16107315312) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738221944865) (lf 122610379350219)) (node (node (lf 117108525703317) (lf 3195139) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 12483067962) (lf 11879702699) (lf 11879702699)) (lf 14430101703) (lf 6376054863)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 15906611405) (lf 486444291670442020)) (node (node (lf 123705863938201) (lf 16912449541) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 990910679573102740) (lf 62129722662957)))) (node (node (node (node (lf 548883) (lf 62129856929895) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 14362402902) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665325) (lf 1777753)) (node (node (lf 1695879) (lf 8121024568) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 12080021544) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728417) (lf 68725987057749)) (node (node (lf 100615985504407) (lf 3293455) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 126458065109076) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1663051) (lf 53332555735073)) (node (node (lf 6241361941) (lf 3162467) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 16040714439) (lf 66528037642343))) (node (node (node (lf 303109) (lf 132507192058063) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 119311441764505)) (node (node (lf 1812111379) (lf 8389492796) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 105565196386356) (lf 4094042157) (lf 4094042157)) (lf 5570650179) (lf 139103053766813)) (node (node (lf 48929945329673) (lf 3211553) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959840803) (lf 128657491050586) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 9445746397716005191888)) (node (node (lf 2080595991) (lf 327685) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 8855446076609906966672) (lf 59930565173323))) (node (node (node (lf 684626317392527492) (lf 141303419363565) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 14362484822) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691405471) (lf 16711884953)) (node (node (lf 46731190542357) (lf 141304224555201) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295867589) (lf 53332690034767)) (node (node (lf 7969822190145161560200) (lf 3178801) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 270246767524872212) (lf 131956831289446) (lf 270246767524872212) (lf 270246767524872212)) (lf 7315497029) (lf 59930430972003)) (node (node (lf 35736342749209) (lf 15033171973) (lf 35736342749209) (lf 35736342749209)) (lf 279255615845777434) (lf 51133264076869) (lf 130857655943338))) (node (node (node (lf 918828892453732484) (lf 9445818464107209818288) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750325256) (lf 16912621692) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064398032928) (lf 122060556427466)) (node (node (lf 7822122132367603810436) (lf 3293443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 15637995717) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (lf 12819308727) (lf 5436465223) (lf 56631493189671)) (node (node (lf 8264866511433774596240) (lf 1187975) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 990910679573102740) (lf 68726792429613)))) (node (node (node (node (lf 1335429) (lf 62129856897071) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 15033491552) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 66526963769431)) (node (node (lf 927837191354318982) (lf 17249018089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 14227767336) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 6715326495144419672198) (lf 3227925) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 138552693194836) (lf 132504104607917) (lf 132504104607917)) (lf 58829174300739) (lf 436900846807679008)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 62128917192783) (lf 62129454227497))) (node (node (node (lf 1351813) (lf 1080995317913796814) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 1187880) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 16711885015)) (node (node (lf 3422740499) (lf 141304224522429) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 123157382692916) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 88520954929301) (lf 3227941) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 15033204832) (lf 33538930286643) (lf 33538930286643)) (lf 1053955576194228418) (lf 9445746397715736690848)) (node (node (lf 10805829787) (lf 12214255621) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 5704933395) (lf 495455339820105802))) (node (node (node (lf 368645) (lf 132507192074417) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 15033573472) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 51133398278171)) (node (node (lf 83418980732527781374738436) (lf 141303419248833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 6510338135)) (node (node (lf 32437673615379) (lf 3309873) (lf 32437673615379) (lf 32437673615379)) (node (lf 103366442524820) (lf 136355146301546) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 59930162520101)) (node (node (lf 53330676293661) (lf 15435874309) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 414379549934633028) (lf 62129722712109))) (node (node (node (lf 253959) (lf 811059) (lf 253959) (lf 253959)) (node (lf 58827026571307) (lf 102264782405656) (lf 58827026571307) (lf 58827026571307)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (lf 15638077637) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3244363) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 6375989323) (lf 495453140528185382)) (node (node (lf 2617548835) (lf 1105960) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 52232775720983) (lf 132507057873101)))) (node (node (node (node (lf 1597575) (lf 61030076833871) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 53332287332377)) (node (node (lf 401425) (lf 16711884985) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 819240) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 123709890978005)) (node (node (lf 1253401) (lf 3211543) (lf 1253401) (lf 1253401)) (node (lf 1080969475564863632) (lf 126458199326806) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 12175328513094859710530) (lf 141302345490653)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 14027448525) (lf 136905372803303))) (node (node (node (lf 319495) (lf 1974385) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 4362592303) (lf 136904298930389)) (node (node (lf 10134659219) (lf 140754468700348) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 131953475846196) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 9298167940976811344076)) (node (node (lf 101715094446217) (lf 3211559) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834773) (lf 136354475212896) (lf 33538661834773) (lf 33538661834773)) (lf 5436448843) (lf 6778806339)) (node (node (lf 10671579287) (lf 12885426181) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 6107586627) (lf 131407546245323))) (node (node (node (lf 1286289) (lf 141303419347153) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 15436226662) (lf 31339370061861) (lf 31339370061861)) (lf 864796144030826654) (lf 423388948615282714)) (node (node (lf 99516339626131) (lf 1157563658807279808) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 12027736550504384708614) (lf 6376087639)) (node (node (lf 10404224882845128286226) (lf 3211577) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 59930162274341)) (node (node (lf 106113677910169) (lf 16107044869) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 414379549934518292) (lf 68726792478797))) (node (node (node (lf 647199) (lf 2040023) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 119856968712216) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744825) (lf 68725987057755)) (node (node (lf 47830836371475) (lf 3195149) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416622121) (lf 128655746220096) (lf 35737416622121) (lf 35737416622121)) (lf 15638143185) (lf 1008928926440472734)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 14027448523) (lf 16040911047)) (node (node (lf 3422871587) (lf 12214919222) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 423386749323591702) (lf 139104396091597))))) (node (node (node (node (node (lf 155655) (lf 1135037413930401964) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 122609976533143)) (node (node (lf 1695889) (lf 136354878636214) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 131951596797976) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171361) (lf 68725718605901)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446957) (lf 119860995244116) (lf 62126769446957) (lf 62126769446957)) (lf 1044953874094915720) (lf 53332690051105)) (node (node (lf 4093911069) (lf 3277149) (lf 4093911069) (lf 4093911069)) (lf 31339772715033) (lf 14966972619) (lf 62129454243941))) (node (node (node (lf 1089541) (lf 132507192090855) (lf 1089541) (lf 1089541)) (node (lf 98967120789636) (lf 16643981319) (lf 98967120789636) (lf 98967120789636)) (lf 9298023808194401697964) (lf 123709622509781)) (node (node (lf 1712273) (lf 2072701) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 16912449576) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 48930482233367) (lf 3244315) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (lf 129206375243971) (lf 141302345490593)) (node (node (lf 1302559) (lf 1187973) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 16174948557) (lf 1925227))) (node (node (node (lf 1630343) (lf 508967238012370992) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 14227767313) (lf 100617059360931) (lf 100617059360931)) (lf 4228309023) (lf 16711950553)) (node (node (lf 29138736029715) (lf 141304224751809) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 116560447045686) (lf 12684992677) (lf 12684992677)) (lf 13758931139) (lf 9298167940976408625308)) (node (node (lf 7969822190145161576596) (lf 3244331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 270246767524986900) (lf 16643981412) (lf 270246767524986900) (lf 270246767524986900)) (lf 6241787981) (lf 7181459523)) (node (node (lf 14966841503) (lf 14362386518) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 51132995625029) (lf 130857723322538))) (node (node (node (lf 1417373) (lf 9445818464107210014928) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325284) (lf 16643981329) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533936) (lf 122610379350171)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 6376054815)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 8707854109071898132676) (lf 486445941139210276)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 120960776315028) (lf 68727060930637)))) (node (node (node (node (lf 548899) (lf 7584211051) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 53332287348821)) (node (node (lf 1433759) (lf 8120893496) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 12214255656) (lf 129205167038635) (lf 129205167038635)) (lf 106115288670369) (lf 53332555767837)) (node (node (lf 118209782161559) (lf 3326223) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 128657088397396) (lf 106114751783085) (lf 106114751783085)) (lf 43435877294147) (lf 436900847076180048)) (node (node (lf 6241624093) (lf 3309923) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 16040845519) (lf 62129454243881))) (node (node (node (lf 565253) (lf 132507192058031) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 10200743953) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808193998979228) (lf 15101272279)) (node (node (lf 3422724115) (lf 8389361724) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 116560312827956) (lf 7315267629) (lf 7315267629)) (lf 6644392003) (lf 123709890928845)) (node (node (lf 3246879176145877778452) (lf 3277089) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3959840787) (lf 131956025983066) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 8302034753247350751392)) (node (node (lf 4228112411) (lf 1089576) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 5839167571) (lf 59930565173291))) (node (node (node (lf 237585) (lf 132507192107217) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 14630469649) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691372719) (lf 1794139)) (node (node (lf 46732801155093) (lf 141303956250849) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 12214632502) (lf 1433647) (lf 1433647)) (lf 954875284410613892) (lf 6510338139)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 136354877866086) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 57731139264581)) (node (node (lf 53328528793625) (lf 15033475168) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559979) (lf 51133264076821) (lf 1941613))) (node (node (node (lf 253969) (lf 9445818464106941382832) (lf 253969) (lf 253969)) (node (lf 3837174995301750308872) (lf 10200875032) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292766964886405152) (lf 122060556427418)) (node (node (lf 7822230220957683957892) (lf 3326211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 13356277897) (lf 123710025162959)) (node (node (lf 120409073901723) (lf 3342663) (lf 120409073901723) (lf 120409073901723)) (lf 12416639143) (lf 6376005711) (lf 495453140528414790)) (node (node (lf 8265006124671624773776) (lf 10200743943) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860085) (lf 1761367) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1597573) (lf 7584211023) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 819207) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 53332287348761)) (node (node (lf 1187857) (lf 17249018073) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 14362001448) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 7895918115861830975622) (lf 3277077) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864788446912544912) (lf 119861129461846) (lf 864788446912544912) (lf 864788446912544912)) (lf 58829979639883) (lf 436899747296051232)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 62128917192781) (lf 66527500738601))) (node (node (node (lf 1613957) (lf 1080995317913796782) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 4362592315) (lf 14564384921)) (node (node (lf 5570224147) (lf 139104127525053) (lf 5570224147) (lf 5570224147)) (node (lf 3984766962290204688420) (lf 12080414772) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 13624729795) (lf 139103322218653)) (node (node (lf 101715094462601) (lf 3309861) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638579237) (lf 126458870415456) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173263995074) (lf 9445746396616225063072)) (node (node (lf 10805829783) (lf 12214902838) (lf 10805829783) (lf 10805829783)) (lf 864792845495992472) (lf 6107619411) (lf 495455339820105770))) (node (node (node (lf 368669) (lf 141303419347177) (lf 368669) (lf 368669)) (node (lf 31338833174565) (lf 819217) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299327662) (lf 51133398212635)) (node (node (lf 86321931657363) (lf 1157563659344281824) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 50029859659795) (lf 3326257) (lf 50029859659795) (lf 50029859659795)) (node (lf 101167217803412) (lf 138554169589866) (lf 101167217803412) (lf 101167217803412)) (lf 14832738507) (lf 55531981545509)) (node (node (lf 53330676293657) (lf 15436128358) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 414379549934632980) (lf 68726792478821))) (node (node (node (lf 385031) (lf 679987) (lf 385031) (lf 385031)) (node (lf 32438613270563) (lf 105563317338136) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744829) (lf 1810525)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (lf 14027366537) (lf 1008928926708973774)) (node (node (lf 981886983952629915) (lf 3260747) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 6375989319) (lf 495452590436827174)) (node (node (lf 2885984291) (lf 12080021511) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 48934106488855) (lf 132507057873069)))) (node (node (node (node (lf 1335443) (lf 7449960527) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 15704342535) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472861) (lf 66526426865689)) (node (node (lf 663569) (lf 141303956185305) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 15435874344) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 18143619768341) (lf 3277079) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 128657222615126) (lf 3691421747) (lf 3691421747)) (lf 12175328519692063703115) (lf 123710025212065)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 15101206735) (lf 16175145191))) (node (node (node (lf 581639) (lf 62129722695761) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 12482723857) (lf 56628540203047) (lf 56628540203047)) (lf 4362592287) (lf 123709622493337)) (node (node (lf 10403094675) (lf 139104060407996) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 8265136760400524181660)) (node (node (lf 119309428007061) (lf 3227943) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 138553498501216) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 6778806307)) (node (node (lf 12819095707) (lf 12885991488) (lf 12819095707) (lf 12819095707)) (lf 33539064487979) (lf 6107586579) (lf 131407546245291))) (node (node (node (lf 1417361) (lf 141303419347121) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 15704342545) (lf 26940786647049) (lf 26940786647049)) (lf 860289795624386718) (lf 423388948615217178)) (node (node (lf 117108525670547) (lf 1157561459784024256) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 3277117) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 15906513101) (lf 486445941139456068)) (node (node (lf 123705863954585) (lf 16107217008) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 121510599237829) (lf 68726792478765))) (node (node (node (lf 647215) (lf 2039991) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 123155503644696) (lf 58827831861283) (lf 58827831861283)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 47832446984211) (lf 3244301) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 131954281152576) (lf 62125695688745) (lf 62125695688745)) (lf 15638077577) (lf 1004422578034032798)) (node (node (lf 1946378261) (lf 3244369) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 14027448519) (lf 131407143297191)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 396364601467912214) (lf 139104396091565))))) (node (node (node (node (node (lf 286727) (lf 1135039063399170220) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 14967038103)) (node (node (lf 1302663) (lf 2039929) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 136349643374616) (lf 129204361732267) (lf 129204361732267)) (lf 106115557105825) (lf 68725718605853)) (node (node (lf 100615582834835) (lf 3211535) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446953) (lf 123159530176596) (lf 62126769446953) (lf 62126769446953)) (lf 1044953874766020744) (lf 53332689952801)) (node (node (lf 6241394717) (lf 3342685) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 16040714443) (lf 66527500755045))) (node (node (node (lf 73733) (lf 132507192090831) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 16644104312) (lf 810742502000967812) (lf 810742502000967812)) (lf 9298023808194401697948) (lf 14564384981)) (node (node (lf 1204243) (lf 68726792364093) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 100067638165556) (lf 7315234859) (lf 7315234859)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 48932092846103) (lf 3277083) (lf 48932092846103) (lf 48932092846103)) (node (lf 3691405347) (lf 14630551642) (lf 3691405347) (lf 3691405347)) (lf 129207314784459) (lf 141302345474265)) (node (node (lf 2214846491) (lf 10200743941) (lf 2214846491) (lf 2214846491)) (lf 106115288719513) (lf 132506252353741) (lf 61030211084363))) (node (node (node (lf 1122313) (lf 508966138500743216) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 14228267092) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 15101272217)) (node (node (lf 46732801122323) (lf 141304224686305) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 117659958689846) (lf 15906218149) (lf 15906218149)) (lf 14295802051) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 3260715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 252230719546621972) (lf 16912449636) (lf 252230719546621972) (lf 252230719546621972)) (lf 7315529805) (lf 7181459491)) (node (node (lf 8191210140627843104918) (lf 14630469637) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205571098) (lf 51132995624981) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 9445818464107210014896) (lf 1679517) (lf 1679517)) (node (lf 3837138962656239321096) (lf 16644186232) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 292768064666533920) (lf 121510733373595)) (node (node (lf 117110136348821) (lf 3227907) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 15503909063) (lf 123710025195735)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (lf 279253416822489110) (lf 1695823) (lf 1892455)) (node (node (lf 123708011454617) (lf 139271) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 118761551593620) (lf 68727060930605)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584211047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 66526426882133)) (node (node (lf 1695903) (lf 66527433523256) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 12482723880) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 100615985488019) (lf 3178773) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 131955623329876) (lf 132503030849709) (lf 132503030849709)) (lf 58829979623499) (lf 436900847076180000)) (node (node (lf 10805813403) (lf 3342697) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 8781650092566125297862) (lf 66527500754985))) (node (node (node (lf 1122437) (lf 131407411994831) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 10201735192) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 136904298930391)) (node (node (lf 5570207763) (lf 68726725247036) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 117659824472116) (lf 4094009381) (lf 4094009381)) (lf 3615931174303144902723) (lf 139103322218709)) (node (node (lf 3246879172297385738248) (lf 3293473) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 92484965266054652776169490) (lf 136354072559706) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129207314768067) (lf 9445746397716005191840)) (node (node (lf 6375596059) (lf 12080021509) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 6107603027) (lf 59930564976683))) (node (node (node (lf 368657) (lf 132507192107185) (lf 368657) (lf 368657)) (node (lf 1035927981061849222) (lf 14630920282) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 106115691372703) (lf 52233044189211)) (node (node (lf 46732801187861) (lf 141303956250817) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 53332690034719)) (node (node (lf 50029859676187) (lf 3244337) (lf 50029859676187) (lf 50029859676187)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (lf 3984911095072614334532) (lf 57731139264549)) (node (node (lf 53330676293663) (lf 819205) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 48933972254741) (lf 62129722712165))) (node (node (node (lf 385041) (lf 9445818463007429755056) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 999920078253801626)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (lf 14027382921) (lf 123710025162911)) (node (node (lf 120409073868947) (lf 3162443) (lf 120409073868947) (lf 120409073868947)) (lf 12819292327) (lf 7449747535) (lf 495453140528414758)) (node (node (lf 8265006124671490523280) (lf 10201653272) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860077) (lf 48934106587207) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1204359) (lf 7584210991) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 1106020) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 66526426882073)) (node (node (lf 139273) (lf 17249018041) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 14630469672) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 7896026205551489900678) (lf 3293461) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1080961229026328720) (lf 123159664394326) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 58829979607107) (lf 123710025212121)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 12396644407632502292496) (lf 66528037642281))) (node (node (node (lf 73735) (lf 1080995317645164718) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 136903762043033)) (node (node (lf 3422773267) (lf 140754468831452) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 111063963566275) (lf 139103053717709)) (node (node (lf 88520954912905) (lf 3326245) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638579221) (lf 128657893703776) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173398212802) (lf 6913040483)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 1116998273120780468) (lf 5839151171) (lf 486447590205374506))) (node (node (node (lf 630829) (lf 132507057856721) (lf 630829) (lf 630829)) (node (lf 57727112241189) (lf 1187940) (lf 57727112241189) (lf 57727112241189)) (lf 864796144299327646) (lf 50033349713947)) (node (node (lf 99516071190675) (lf 1157563659344281792) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 138550679928886) (lf 3154468903) (lf 3154468903)) (lf 12027664488512300269574) (lf 6510338127)) (node (node (lf 50031738740763) (lf 3227955) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241058964) (lf 136355548954736) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 59930430971973)) (node (node (lf 87045020344130017658339344) (lf 15704342533) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 396363501956268052) (lf 59930565189709))) (node (node (node (lf 647175) (lf 6577340466) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 116558433779736) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 53332555817045)) (node (node (lf 47830836387863) (lf 3293449) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 12885721152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638143173) (lf 1008928926708973726)) (node (node (lf 981886983818403986) (lf 3342667) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558581) (lf 7449731143) (lf 16040927463)) (node (node (lf 6644080675) (lf 12080701492) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 47834326425623) (lf 139104127639757)))) (node (node (node (node (lf 1597587) (lf 7449960495) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 66526963769369)) (node (node (lf 1187977) (lf 141303956185273) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 15704342568) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 13745439023113) (lf 3293463) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 141302345490649)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 94300641436780481776877592) (lf 16174948559) (lf 16712016103))) (node (node (node (lf 1122439) (lf 62129722499121) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 12483436602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341815) (lf 16711885013)) (node (node (lf 10403111059) (lf 1153060608667254972) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 101715631349897) (lf 3309863) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538930286629) (lf 15435874404) (lf 33538930286629) (lf 33538930286629)) (lf 6241755211) (lf 7181492323)) (node (node (lf 14966579355) (lf 14227767301) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 1744981) (lf 130307900137643))) (node (node (node (lf 1679505) (lf 132507057660081) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 15704662122) (lf 57727649128485) (lf 57727649128485)) (lf 1581121) (lf 414381199000682522)) (node (node (lf 117110136283283) (lf 3162371) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 14430036163) (lf 6376087631)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 14832738501) (lf 486445941139456036)) (node (node (lf 123708011454623) (lf 16643981317) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 121510330671253) (lf 68727060930661))) (node (node (node (lf 9961593105864873607174) (lf 1892567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 10201366552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744817) (lf 51133398294605)) (node (node (lf 47832447049751) (lf 3260685) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (lf 1044953874766020804) (lf 1843297)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (lf 35737953558569) (lf 14966989007) (lf 15503777959)) (node (node (lf 3422904355) (lf 12483354682) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 423386749323493398) (lf 1135039063399416012))))) (node (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 999917878962077846)) (node (node (lf 1433735) (lf 8121024600) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728433) (lf 53332555767885)) (node (node (lf 118207768879251) (lf 3244303) (lf 118207768879251) (lf 118207768879251)) (node (lf 91880723694654925561987088) (lf 14227898452) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1044953874766004360) (lf 53332555800657)) (node (node (lf 4093878293) (lf 3318163) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 14966972615) (lf 57731273498665))) (node (node (node (lf 172037) (lf 132507192090799) (lf 172037) (lf 172037)) (node (lf 98967590576260) (lf 16912449543) (lf 98967590576260) (lf 98967590576260)) (lf 9298023808194401632412) (lf 136903762043093)) (node (node (lf 1543675923) (lf 8389492828) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 48930482233365) (lf 3178785) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691405331) (lf 126458467762266) (lf 3691405331) (lf 3691405331)) (lf 120410416439491) (lf 123709890896033)) (node (node (lf 2214846487) (lf 10201636888) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 16175079633) (lf 61030211084331))) (node (node (node (lf 9739988966106397196292) (lf 132507192107241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 14362001425) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 136904298930329)) (node (node (lf 29139004497941) (lf 141304224686273) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 119858981978166) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 53332690034775)) (node (node (lf 7969822190145161576584) (lf 3309867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 270245118056103956) (lf 128658296356966) (lf 270245118056103956) (lf 270245118056103956)) (lf 6241755205) (lf 106993846205060452603936802)) (node (node (lf 1318945) (lf 14630821978) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 46734814781461) (lf 129758144315562))) (node (node (node (lf 1679533) (lf 8892402629997261095088) (lf 1679533) (lf 1679533)) (node (lf 3837174991453258285064) (lf 16912449553) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666468384) (lf 122610245001371)) (node (node (lf 6641530511650192507012) (lf 3260675) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 123710025195727)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 5436465227) (lf 57731273252903)) (node (node (lf 7084274890716363292816) (lf 1105937) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 120960574849172) (lf 68726792429645)))) (node (node (node (node (lf 1204357) (lf 62129856897103) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 15033171975) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 48934106603545)) (node (node (lf 1695919) (lf 66527433523256) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 12885426216) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 118209782145171) (lf 3195157) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 136353669906516) (lf 132504104607919) (lf 132504104607919)) (lf 50033081278531) (lf 436900847076114464)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 1712209) (lf 66528037642341))) (node (node (node (lf 1220741) (lf 131407411994799) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 327697) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244535) (lf 123709622509721)) (node (node (lf 1812127763) (lf 141304224653533) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 119858847760436) (lf 7315234853) (lf 7315234853)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 3246879176145877762056) (lf 3178789) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 9445746397716005126304)) (node (node (lf 3468267126628559306774) (lf 12080685108) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614280857) (lf 5704933443) (lf 58830516477995))) (node (node (node (lf 630801) (lf 141303419363561) (lf 630801) (lf 630801)) (node (lf 1035927981531652230) (lf 15033171985) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 105015911309487) (lf 51133398278219)) (node (node (lf 83417800140907063963435012) (lf 141303956119745) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (lf 56630151012419) (lf 53332690001999)) (node (node (lf 50031738724379) (lf 3260721) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442524836) (lf 131957099724906) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 59930162520133)) (node (node (lf 53328528777241) (lf 1089636) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 51132995510293) (lf 68727060930667))) (node (node (node (lf 647185) (lf 811091) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 100065759117336) (lf 32438747504683) (lf 32438747504683)) (lf 106115691421873) (lf 120960977551514)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 14564335813) (lf 122610245099727)) (node (node (lf 837756402579759250) (lf 3195211) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819292311) (lf 5302214727) (lf 468430992672604198)) (node (node (lf 1335331) (lf 327687) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 48934106587159) (lf 139104396091627)))) (node (node (node (node (lf 1335431) (lf 7449960551) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 15435874311) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 66526963769429)) (node (node (lf 270353) (lf 16712016057) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 15033172008) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 105181121517887267174711324)) (node (node (lf 7896026205551422750854) (lf 3326229) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1080969475564880016) (lf 14362116182) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 12175256455500821782594) (lf 123710025212113)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 12396716465226540220432) (lf 13282196226605860044840))) (node (node (node (lf 188423) (lf 1076488969238724782) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 12214255633) (lf 56628003266595) (lf 56628003266595)) (lf 4362592311) (lf 15101272277)) (node (node (lf 5570256915) (lf 140754468831420) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 139103053717661)) (node (node (lf 119307817394325) (lf 3162407) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661834789) (lf 131956428636256) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 7181475939)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 1116998273120780440) (lf 5839151123) (lf 495454789460115498))) (node (node (node (lf 9887797121271134814212) (lf 132507057856689) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061863) (lf 15435874321) (lf 31339370061863) (lf 31339370061863)) (lf 864796144299262110) (lf 423388948615282762)) (node (node (lf 117108257235091) (lf 1157563659344150720) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 105565599039546) (lf 4228243499) (lf 4228243499)) (lf 12027736546106338197510) (lf 6510338079)) (node (node (lf 50031738707987) (lf 3277107) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 138554572243056) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 59930430971941)) (node (node (lf 87046200935750735069642768) (lf 15704563818) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 414377900465750036) (lf 59930565189677))) (node (node (node (lf 385055) (lf 2040039) (lf 385055) (lf 385055)) (node (lf 58827026554915) (lf 117657945423896) (lf 58827026554915) (lf 58827026554915)) (lf 106115691389089) (lf 53332555817037)) (node (node (lf 47832447000599) (lf 3178765) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (lf 15637979273) (lf 1008928926708908190)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 4058707078566841499718) (lf 15638257831)) (node (node (lf 2886000675) (lf 12214255623) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 423386749323591750) (lf 139104127639725)))) (node (node (node (node (lf 1597603) (lf 7449927759) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 12691900403601495457816)) (node (node (lf 1319057) (lf 141303956054201) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 16107044904) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 123709890977949)) (node (node (lf 31337759301653) (lf 3162395) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187619) (lf 136353804124246) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 123710025179297)) (node (node (lf 14832607389) (lf 1187845) (lf 14832607389) (lf 14832607389)) (lf 106115288719541) (lf 132506252353743) (lf 16712081641))) (node (node (node (lf 1237127) (lf 508967238281003088) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 12885426193) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341807) (lf 14564368537)) (node (node (lf 84672462880915) (lf 141304224751857) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 102266795671606) (lf 12685025453) (lf 12685025453)) (lf 11953868503918561476612) (lf 9298167940976811278492)) (node (node (lf 6789122479188201341064) (lf 3162411) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638464533) (lf 15704342628) (lf 31339638464533) (lf 31339638464533)) (lf 7315497035) (lf 6913024067)) (node (node (lf 12819095703) (lf 14228168788) (lf 12819095703) (lf 12819095703)) (lf 33539064422427) (lf 48933972369477) (lf 131407411765419))) (node (node (node (lf 1286277) (lf 141303419314353) (lf 1286277) (lf 1286277)) (node (lf 57728185999397) (lf 16107044881) (lf 57728185999397) (lf 57728185999397)) (lf 35738222010401) (lf 423388398255423514)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 4058562945784431853606) (lf 123157785346106) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 15503777987) (lf 6376087583)) (node (node (lf 120407194837147) (lf 3178821) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 15906480325) (lf 468429893160960036)) (node (node (lf 106113677893785) (lf 16644087928) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 120960776315076) (lf 62129722662989))) (node (node (node (lf 1302673) (lf 1892535) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 126454038577176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 84022336846697872777953286) (lf 3293453) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (lf 972891882010476680) (lf 53332690051161)) (node (node (lf 6241361947) (lf 3227993) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 6644129827) (lf 12885426183) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 423386199232135190) (lf 1135039063399415980))))))
set_option maxRecDepth 524288 in
private def p2473764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x292403f89e90172045c43d8a6519eb1834679c5ab0bf133c607b85f899df0c144204ced8b5617425c8cb910bed33ae39b87cd0eb933a61d38a3899cf140425b85d499cb0f7445d4ce38da21c2a670c5ab0ba5337e0e5871099bb18f45324cdb8d3a22e266cc5ad0ba5335e33a85d299ab0e644454cd38a6219c2668c7931461333e2d586890ba5333618d8ca49997028404f808100fe1254664c87b08b5331e191835e998b09444204cc38f0a221a660c42d087a124c2038a3c997f1e044434cbd873e125a65dc793110d32e62da88de996f03dc217835e996b1f2c45d4cb386e62232658c1d308661192657c5af0b622e2a656c7370faa12f43ad4cab8fa622a2654c43706bd329e1918874994b10dc1ae4ca38c12222a650c7370f9a1e3c3ad4c9f801a24e4470c99911c132760e88b99973201f264dc0f706c1326618d835e992f1edc3d9853f0a2d325606383429927205c52e4c91902e1db2647c3df08c93236114876c99170e34644c31d07be0d02643c5ab0da217da47bc8f700ad321630486310c9229245168c838b56320606585d298ff18244434c7d873628c263dc32111bd2e4626684b70a01237e46f8b9098f30dcc1ee8497148131de1fa88aa98eb032c1a14c7384ea09ec32c8657029e055c28a850d171531c639b8c6f8fa61d6a4b6c99712d9109625885510995108e212806308452ffe4638c6d17f21fe45ff4c6d917222dc35b8c1e98d71cd439b8b4b10462d42634c345068e0dcc1ee849697f3106c5fc4c6783c61acc3964c658ac201a4359880298c715742654c61962e1e0c58c4c5f98b61fec3fc8ba100d2317620d88b898b722d445b8419174131660d981bf09252e863548ba098af07940a34c558c8a1cc2629c41706a131461c6888a988717742834c3990da0b9c4314c378d8e1c32604c9d50fa627325e9c9dd18122f4c6098373024a30944d24bd3981227745e9887b13620ddc4d44c2b8d12229a5e9cc0906e6277409289a5135a21ec43c889317a626c44e089bd185626e446789c90c163142615c37d135130264ee8c3b181230da609c7810f3a310a604cc39024a26941d78c13181230ac09286491349309632488a0982730e409289a518263092628c3af1855304e61c8c131372233c4e48125134a0ebc304860b17a626f2609cc39182604944d28c25875e3094615cbd3185530963208c2a982704944d28c25181318241d788a110f621dc4d889d118263022612cc390c1204944d283af10ee27445e989bd0c16272446589d9135200a4012878b18492f4e4cf802301c62f4c1a88c4f85860d4a623c41f083a311a626c6370bc531061c9888a824b31044ee8125073626a2092cc41024a2772625c3e5078531262728504988f1fe40344c018056009c600490b88020d3a092c125111523b603e88ed121531161f583c2988727445fa89cc988330e407b8c3a984f16cc3638658824b309c0924c3f82da0f6a61ec78d1111307620b88b8824b30e44ee89c1024a307261dc87b136130e643c89c0986f2ff44d64c358f9622a2619c7f910d9307e3fc8c1e98632034617c7350ed530b639a876e9857301c4de4c298e6a20343c1876c984f03dc4d8861510f62772612c30504d5308e17780909843175c4de4c1f8ff601a2604c781005200946044c1d90fa2744444878d1351306e40b877298331aac60bc4c90bbd3056191835c9293252448fc997123d304e11a89a8825f009c012812e9823070c22c492193322482607c40707a930361ee8348981710341ea4c0984ce26a2603c02b004e16ac2ea4c0587ca22aa601c6ef0a5619c2600c6890bb12ffe35a88b497bf00ac0138bde97fb00a4013831b06892fee296867097f310640344bf78e7a205c3b54bf58e6a00ac014875e97e719e44554bf18e6a1d7a5f7c43308c524ee4ca893a97db0c745f5c029004e0d125f4c029004a09aa5f3c90712d326544b44be58e7a21d25f1c39f17b92f86339865697bf16b42ea4bdd882e125a5edc4d30e7a20643b54bd9924a25164c9894497af0c741f5834097ab0c6c1bb834497a7178c2f28351033e2f462ae8068979f1cd43ae4bcd882601a25e5c5ad10e92ede2a98bb697930c6c1a1846502360d7a5e3c2cd04f92f164b6899712bd2f0e14987c897831cdc3e687b2977f1cdc3e987b0977b1f4c5bf4bbb8e6e1eda5dcc5550cdd2ede2aa88b4976b03f407d8bb3847208ec5bdcb7b00192ec606085d2975f0f540e1866a975b05b43354bab88920f525d4c4cd0b192e9e25d875a974b03dc1af4ba3846a0d72471c8e3018a23840064b89801a08645c44ba18d4e01a25cfc41117092e763e187c9058e15540344b9b85de08225ccc905172f015c47188f8972b20243b64b9391be03145c8c8dd00192e3e29687c6971b03345c5c00d1713015c46e899711ed2e1e3c7875c970b1fdc3fa8068970710041ea4b818fba2dfe1fa88a896fb149c25a4b7b80fa23844cc890496f3241403e4b7789621f025bac78911112dce3c7888896e32d6c4454b6f81c617925b6c38111152dae1c68ac096d32d945608b67872e2a2a5b2c38507022a3a5b1cb6115820e345524b6186f60e045544b5f96be2d0c5a5878316a92d7e5af8b3d0f122d025afc7850f1e2d225aecb170c222cc25adcb5b16ba2c043088b0496bb185c3068b1496b72c3c58f860b1671) (q (ReplayFast.packedGroup 6 0x28c04f809d00b201743928a551886291435d86c10e6223146bc88c914c22994520878f1af6292466a8889145a0dcc1c08cfd0292043c51c4c4394aa33e43568a511886299469a8a610f1e35dc52c88870c2229245ba8d571a5d35de43e8ce9149134d669a8d771b1721f45244d7f842e0d126bbcd350f36310c5328cf90d5a29443088a4d0d8e16cc39280a3013a35d62fb8d3f899a141269bc0a3013a27a404185050a0e13142734d359886299452c8a550f0a33e43568a5119d235fc5244ce98c22221a649c0a30142201c40b88690fde2972621ccf9188629543928d3f14c2324c43b8a590e6a33a46bb8d1b90f628e2674c0a3014202040418d371a3621b2660c0a1013e10b46608ce90929324e05180a1100e21a469a87ef1926296269fca4d14aa34fc6ba8a409983028404f8cc09aeb35d451a887b10f221dc51c8a4914b2362618d8d858b66360e39a88749a7f360c1ee887b147210dc69f88a110ee29644068d1c9a7f0dcc69f84629b07295445b87cb10ee29643c1880d108234fe1828a309887310c69cc8791491310e6c18cf90d5a294452686cb1186290445f8a6111621c94051809f013a19cc2d98659029634e469f84cd0bfe17dc0768613145a051c0a0889d188534fe051809f013a13fc28285dd14620c14234889d029234fa6c1ccf91186290445f8a610e4a360c1b980a3013e027427f85dd029228c41ca8a2c9b072954266887714b235863c18c3099f3295439287150146027c02c805d0ce629a435f87311b06358446888cb148229941c68d4319f1360e38a80a30e4a027c02c805d0d7e1cc43398d8514ca360c3c08a6914aa19cc5b9878514c229644538d87814602843e587d310ce208c52e4d8594d236066c08a549b071c540518725013e016402e86bf0e6229a452a8673111229946c0c8cb1ac135fe4408a391aae2222687cd571a1e28e269cc42d086634e26bec397111134a6051809d0f021e2469485049af718346964d7991821cc26bbc7811a0e1db267cccf9146932fe25b85d08e4b32fc392864314c935d6050809f075a2f726a3cd4708c535ce39b875c99bb21c41ae4907920e01f2392c609111632fc3928cdd17c72f8c3228a2c97c70e641c38393148228e45f18a3499bb0dcc65f872500b201743398a690d8218ec6aa8a2d0732290265fca4d00b2017435d8cdd0bb6189452886cb0c1229242d980a3013a17dc2668cbf0a0135c621e8cc69adf1f3c4534d6d81820d0a6b5c20b0eb935a62d98cf09acf28b407183ab029133e61c0839919fa28e4516810501c633e26b2c8891ab70e5c51847159ab61c54041807f0df21a6437d4d5b9ab634326b1c781111135865308d5f8fba229a6aec8350f81356e4408a390e2a355c69888889ab31e4c52a4d57813e02741b9837b070e28d4516862901c605226aac0a1013e340c24b4d538f96229a6a8c3eb1155353e3ca88889a9b0dcc44487951461352e04f809d02160ea40a34d4986360d026a3c3dd0f9622da699c0c11a65351606e83549a87027c04e837307020e6451c8a2d021618a40a34d41876a038c1db4d3f83a628b2699c4b70bc932a610b8bce8e2b32a452287151a66294269ec2170ebd34ee30b88869a730f5451e4d378146028443588af10cd34d605180a1117e1e644354d339a1a185c4438d3199a22952697c881147134b652a8d2b8f1e221a694c4e514b12f9e5f3807c9a4f2964051809d09ca1e7431885049a4b0ebc1d68a2d1482348e30c8d2183a61c3268fc0cb068934763c08a551462346639a8d15846a1db238acca90e2a343643c8a649a170c6c43a4715948a32a43728a4d0b5a342c51a87151a1a290468a8a3906f634644444d1b8fde20da68cc0a3013a1e0428284e514b2345e3c68a309a2b19cc68a8a2d0c36320268ac09f013a344e08583a5028d344630d888c9a1f027c04e837307263442686cca90dca293452285ad0e2a19cc1c68d0c9a1732a43728a4d148a1c6438a8d0b0ce616b46878a391a2a34366898d0c9a2b028404f837307022f745204d138146027c04e88890f0214142838603096e050406085d69a1f027c04e8be31482343c66a8d11945a042c0a34cd58c363352687c37307423436445861b1459043e02c89a30216043c0744be38142027c5f14d0b9952017402c86c30dca1b02654c08300fe1be438a8ca89a0f08d45184cfd813e02741b98399028e28b2654ca45149233f45328ca90ce6341c5168a490c1a342663e888a9a0f183404f809d028234160608ce099fb291404e8ca9013e33f40a38a2d1492183c2d586c510f633c451c4d0387ba22aa67ecca91492291436286730146027c04e808313d201644d18cfd1a0628b40a080eb003a341443b84e70a093416051809d010627a402e89a309961e7427384fe9a0733f451a8d018c1e320a67fc21706912fc610b8bf099fb16ac43d83af147228b467bc0f719ed33ee26684fe99eb020c03f86f8995303b45228a490b561b146548cfb14c932a652286c519ea03b452485ab195228b467bc60f0bf132a651a809f013a01644d18ca9020a0ea40758148995303b404f809d00fe27a451c8117063602e40a48373076232a45204cf5813e027403f89e919ee33d4532887b022a0ebc0a44cf581da33d45244cfb8c1a17e267cc09f013a01fc4f48113022e0e840a44cf781da) (ReplayFast.packedGroup 6 0x824c3c9fd00412606506802092ff27a4010497393ce0082043c0870041021604280208087010c01040418082008201ec03d004125764cd802081130224010403f807e008202bc95d00ad00364ae800c92a725744a9493592ba24d248bc95d122d01f64c3807c91d3261c474496f930e2602496c987125924764c3891c91eb261c47a4915930e2452475c99311d5239e4c988e692af264c4b9494f9326253a47ec99511f923964ca88e492ab26544bf4931932a24c2488c995122123ce4ca88f2928326644b7493f93322502487c999121d1d1e4cb8746926f265c49f4909932e24da3a3c9890e8d24064c58746865b255c19648fd92aa0cb203ec90900f9015e480805691f723ec02b48eb91fa015a006c8eb001923a6474800c91cf239c00648e591ca0032717c78d153d2f261bc8bc8976b00dc5da4bb380722eca716cb71167136361c98d1098bf231c62f48dd80522372654c63d1b19306e39e8c1a98cf1e1c6544c519192319a5fec37b17f916563088c50820300dc080430981320c220eac09703a9075e04b81d681a3009c068430781320c1a10dc02904350876014821c81ff00dc07f423f807208fa11ec0390479090601c824089ab00ec26a44d98076136226bc03b09ad130601584c0897f00ac25f404781361652012c025008d165e04d8596819f009c0674225856e0892715c8c31bb9352e1d6890a8c6b18d46a54c638066318a273c04309cd16a605185a881cf00bc07340e9805e03a2075c02f01d50c56050831486270284189431781420c5a18cc0a10631079e04f81e6809300f402441ed813e07b25e3c2a1178d07a604f81e8822300fc0884113807e044a08ac03f0229093e020824e849301041244117807e045a113c031044d07ae04f81ea849b0104126424b8082092a265c033099508860188220844700c41114ddb805e376a67dc55119f51096019842491bb1cd439f8741001a087446e8997125d38a60e9838b08c9389e308888a9c4b14ac3e34e23880e336a710c7ef116d387e2c5857d10d53876432857f10d9386e295882d0f8138666788a749c2f14ac2c64e1586f22e92709c7bd0cdd384630e8c409bf3063424849058c2a222a47ccdfd103601f4482899911f237e43ed87d900ad383e14182f49c1b18744454e0b837a0f52704c5b31601381e3f887f300d138165c288b69c070a2c1e94903920601f2700c51f0f8137fe15d82969bfb1a3c6fdc3fd115537e645488a707fa0fec3468056818f031c1fe83429bef06241a148ff80ae261c47f4df58db237ce2d985f69be321bc3ad4def8cf22c0a6f6c1e3092537ae39a8b0691c323840064de986e622226f3c057097e23ec4b0c99512c1379616882cf06b9378e14883d29bc321cc6784ddf901a21026eec407116d376e05d818f01d5089610282249a7f163c69f4dd9840e0f4a6ebc7091089375633c88a69ba703dc53a4dd18f9e22a26e7c3dd1151373615b83d29b9708e43a0876c9b9316843954dc785260f4a6e2c37b111137062668dc09b872d6c4434dc18b1e13fa6dfc26d07b536f63ee88a89b771f744204db990de1db26dbc5b3160536d646885a710d51ffe1ed83d303222e723fec7fd00ce1ffa4b2c99712c936ce3ae87630e7212fa6d8c79119dd36be191843d078536b60328063100136ae35188b91b5319ac33482c703222edc03444558ce61a8c38686c7155d114e22a808b08a52fbe54b8b3715be0c145f74da78d6e1ad40344da58d621acc03446cf8d9e1c442b485f69b47019403384209b43182c6764d9f8f0a22226cec353069e066c0744d9b95ca0f9457c4c238082308a6ccc02f006617926cbc8b510da067c6cac2bf0841364e18e831b157d364631385e29b1f28940484d258e6a1cdc5a34903932e240a67dc4b10a6132fe017819b183d311e4e78c4715652e4601780330bcd1c966188bdd0bd6043c051809d0ce61a743518a5116b629142d587250f021b445c885d08e4b30c43928a64990b0c741a04c31990a2f740878c310d461a745288673148a16ac30586d10bee32fc67d4c859862043c3518a450ce634946428a349a4b2f74618810f0d46291434e8a510da219cc2d5860b013e02742e985f90e1a3494060811b01da04fc5164d7782363382618cd770c7a30c45308bdd10ee35dc2f58d8d8f3e34da6c0c7d3114d3436182884498632f7443b8a5914d235dc68685eb1b02295439a87dd186233ec25b875a986321dc52c8bdd1aee34342f58c311b031e0469b4cfb8146027467d4d7b8f061d6a6bbca690e2a028c04f805900ba1b0c6bb86430e6135de3398d809a7b19cc4534d0d80ba0164321863d0d852f765248bdd1a192f5610b8bd498871cd43c38d3c97bb29245ee8881188534be52886991489310e6978c431a2d34be6978a390e2a028c04f805900ba355c1c386c3145a18bc3984c4394d219cc6218a611a5e229c05180a10f9621a44118d7714b935e631587309a5f21f46974d778fa62952697ca391a5e345a69ac73d102e3452697cc4314c2016402e8d5707021b0c4688a409a2f296468b888897bb29246218a61021e1a743518a51148a185c4408a391116028404f837307020dec5208a35118e2f72696ccd5148133e6516810b1471310e62186091a59310e4408d29147222241c28a308e4b043c34e86a314a234ec522410f8e2a))) (q (ReplayFast.packedGroup 6 0x3abc43b8ab50e6a3b8a757c6090b660c74757831d13fa21d439a8ecf1dab21dc57b4ecf9db630c443b8d991da90b662d982d91d9d3b9655e831d10ea1cd476b42b3842a0f8417f82750565375e33988b9116a0f743e587ef15721e441828dd708cd3b4e43d845285b316cc7698a89157a0b64771c8750646115276ec43d08ab21ec55242d9946627cc51a89ad135e16cc43887390e761cdc55b8ecb155210cc2fb82d90ce611546d386570e1619640e8829f0a7215d60ab8b8a85b328cc4f989ad117222d41ee87cb0fde0f0c1e08ab902aa055c6d888e50aea0b644834ed38b660c74757831d0b6622147698edd10ea3b8639d87390e6a16cc2fb85f90cb2195c5e981571d693b7618e85b310ea19cc39a8edd1dad3b7e1f388fa9dbb1cec39c8217063a16cc44285f70bf200ec5e988b907ba0d1c64283c3014e0ddc1c7815511c2246407f4edb8e6a21dc5c88a591da93b4e18e85b31da621d276cc91111f53b4e39a8ed31daf21dc5a64ed38e6e21ec21e8e5d1da62b3a76acecb1a493b4e4d98a391d952f9e5f384d69da3026c04b87109d9f2cec4e58a51152e2ac44fe831d15e63b2c59a8ecd8e6e21d2765cebd0d6e1ad4764cb8517f222da763ca4d0032005400b897297bf17dc5ef870a9d871304006896297bf129c2b485d30ba203142a08bde9d3f0c7443a4a4b9d3e3a4c5258adf15b226d44fd8ae1154e2b7456d86750b5a182c2e88ce10cb2195c25d80cd018a3b0a762cea102b13b0e2fb85f91d7e06a443a8159063e3b06472892285671f5c1594a4b9d26292c5558a8915622acc4d689f314662abc55686750b5a182c2e886590cae12f425d814f02ae17dc2b78ebf10ea0ca44728eb512e223ec3c385190fae27a275fc7350e763ad2525c31d14962c1c5818b010b6621dc6c18b089d7b22d445c841b1709292e18e8e93149627345098b31162e2c9433a85b30c1621d42e88ce10cae1284062853b0bee15bc5efc4c112be259446f874109ad292e5ef8a4a9d5f21d4756c73510ee2a6a5efc5ad063a2f7c756831d0c163af25efc5ad1d263abc5ef831d1d7b21d439a887716653aee39d87390e6a00ec67080c51d653ae60ea8eb791d624aa5efc6750b5a0c7443a8bdf19c2195c39a87390e7603142fb8eb5807615bc759c4d71d6300344b54eaf8b5a0c74756c8750e6a3aae43b8b1894972c8c54a8b1314960ddc754c87b158d292e2d582170c16292c50589c51d4f0c7443a8345190a1ce439d80cd018a0f9c46f88f71d4b1a1c751c4bd0ba13a7e7498b5b1d3e2c3c4ee8b391542288c5a18b2d15d22aec33a85ad063a27f443a85d30e721cec32c870d015205ec06588df02aa249c0ea4e9f9d3e3a6e56f8ad9151a3a6c5704ea192422de274fc88b1d3e2a5c54c8a9115122a4c54a831d0b6619d443a85d10e96221a74fc39115562ac474ecab31d371e4c69d4e998b6617e274bce97072e0e345444e97951e0e445544e959d2a0e141c88aa49d2b2a241bd8a8a93fb0f7c4fe4e939d222c8c36c8b149d231b2c3688b129d1f0a143e24e8d967219e45964e8b8afa161c2824e89885e0f942314e87951e1e4457d4e8585261ffa741c88b11122d743c98e81952e39fe3088a929cfb277459c8a2314c62d54542870d0e16073c0e58e7b8b2616445cc4e7989de13d44334e7781ca10541a84e7581ee17f2739ce7315160e6c5374e73870e0e145354e718bba12c43374e6f959e1f4c5654e6d85da0bc41044e6b8526381c3e14e699c0e1f02733c08f0b061f244f882949ccb161c2c184b49cc7070408a4e6183a61c3a72fc58709cd324639e8c909cbb10cc21e8ac09cb720243d84e59837a05ba72bcd2518dd395639b875a9c8339045a787d31681394e2c588351ca3022c37c46f5806200bc1a946f38dea02343794e4f8112021437c4e4d909e214c3e04e4b8382044a724c4c909fd38c626284fe944b38c45124e478382045a722c7910f2a2d0a721ce4315160dfc5354e43872a0df45374e418f9e1f7459f4e3f95422ba455d8a11168538f6598861d14f938de5148e370fba2cc433c8b249c772b2c5088aa49c7329e407b8ac69c6338c458a861514f5282638a86a1141138de51488a907d62ac433c8aae9c6b0c541608e33856a1f0a718c6110c3a29da607c9990c22279a263c4b1098e2852502c01b140928a66a888a70fba2aca512cb39163e184c5424a2195622ab43088aba943b01940b74a198bea0d8250ac7c113e22012508c21717ad283656583a914f9282633086a513e201a2502c0dd14030d4c1a882c3044127f618e838913f3085c1a049f5885e0df423149f18f820aec3e449ed864610bc1be8ba293d308545e749db8c16333a010c9db0041279e4e189f893c726fc4fa49d7937627c24d1c9b313d9266e4f189e89333272c4f3499793be266a4cac9d71331264e4d789969317269c4ca498993a6264a4c3c9cf131526064d5898892ff26dc4c34973938e26024aec445181d08964d1897e812326844b9403d805a00f2011c02312b901260188224806b00b40244025812a00d401240198032024200bc0170121005600a80908043288401049f9941200824faca05004127c6500802093db27e401049e9945200824f3ca110041266e512802093332874010499793ea00824cac9ed0041264e50c802093172854010498993e2) (q (ReplayFast.packedGroup 6 0xf0c10b80c50196056c4928f9d0832106c52a82171ef60c745f58f9f184a3e3a7cfc217139d3e3e7c78ba111693e7618e8a3f13fe23ac3438bdf1f3721e45774f958c963e0c7998f7b063a2fac45c88b70ce630c43548f8b1f2a0d140658f911f2e30963c08a7d076230927cbc7910f0e3e5c62f8f9990ee274a7cbc87716913e4606587cb1f221d8c2e684bd1da23ae43864f959ef60c745f582171f223e4e12a887b182a2b2a7c8c9cf1f1f1f2c60f8a1314a62d047c6c841107e0bec73d4f8b8f961aa44dd8b85183e2be457d8af50e6e085c3c8875c9e673dec18e8beb08660f7c4fe8463190a0d0c1e183c105f20bfc10680c502b6248c492894504fe3ccc7c4c5af1f0f1d0c43a4f858da23a8643c8a928a9b0a243e1450b87be10cc4f789a9145e192c642894f0a9a142a4a7c3df039a11922a6c2191531142e7bd831d08660f7c750846307860f04642834300f602a40f9815b1246249449888e5129e23ac10e84bb06121a1c28587df0b2615327c1c31d153221dc54d88790e6a2a4c7c0c5ab10e93dfe1ba8f7d90f62a2a7bdc31d07d23de606683429eb719cc2eb4ea1863a10cc1ef83c307820d0c23180a902b60b347504f5785b23d5c7ad8f729eef06dc2494f75803200540204f7395462d647b4c39111121e4c5a24f5b9ed23d6a7b6c7df0b2620fa7b4c6a317223da47b683910712299457e8edb18be2d0c5aa82171c8a33aa7b6cf6d1ed13dc610b8c849edf085c3b14f6d8d4622e41ee831d1ec232147b5c21716853da635188b907ba22d45c8831d077228c45508da91ec23a5c7a8c41b17f22edc2af866f1ea2179a7b0c3431116030430485e29eaf0b647ab8f609ecf21e45904f6596ae20345a64179863a10cc0bc4f6386ee3d727b0caa31ebf21ec56a88771dfa2d324c2c057130a1a5a7aec87b15a93d5e7ab8f5b9eb62a426d4c8b91b5222d27adcb07137e291410b89fd15da317c586879119d62c2c764cebd0d4e1aa47644f57863a0ee46d588791ead3d662c18cfa9eaf1a8c45c88b5058e0f741dc805919ea10843358cc102960f0a6d5c6a3117222d41638b911b563cc40cd8069176e19bc7a8c0bb1cb13cc63518ee38c7a178a16cc2d91dc63cc45558a89156221e474e8aba9e633cc47a88f5596722a5c7858b309ea712dc2eb4f5190f20b627a1c2171d4d3cf633a85ad19013cc677182d91e623d0c79e4f4f8d161a1c5cb4f4d87223c2618e8f089e873cc41c88f491e853d2e1c88f498c2e222a7a3c3451e8b21bc2e3875e9e873cc41c88f4191123cfe3c98b069e7b0c7443c8b0f13ba288c59685ad0cea1b2c43a8c811e77196432b814f1e73055c0aa8b431e6f12ac4fe87370e762384006892912ea075438785390ace146279ac5af0b62237a799ca1311c93cc65488a950b5a19d436588791542185c2e9888b18821c3406083731d2a29ac0e386331e4f042c0a14c818c323202771c2d91dc63c9c5594f298f2635f2793ca8910f22aec3c98f289e433c7443a8f158b762392771c2d9063a3c847988ee307223c2c5a28a55139e2cfc7658af508660f7c1a08f1511113c2e1c88f229dc73c9c7998ee31dae2d62771c9fd1e1627f443b8ee29e673bf4799888115a93cce4fe88791e153cc679082d915462a6451889ab153a3b2c43c8aa11d2e3ccc4444f2185b23c8454c8f3110f22a84799c7851e5d3cc6794887915413cbe43e8a9a9e573a544444f299112220474a4f2185b23c845a28f2b0f263ca2795cf0d1e5321e45ac4f219e423cac43c8b431c8a27f43128d991e513cb652b8a1717313cae7908f27042e33ac4fe887913be3ca65328afd17fe2d52793c87916853c965928f238f262222790cf0d0f261e3443e8b3c9e3f085c699c75f1a660d1278ec7431e3716e443a4f198b1e21a2787c3df16962a6c787838d1e2f322c78ac25d08c53c4e5508ef716a93c4618284629e1f2d2c54d8f0d87222222785cedb15f93c261f38f0784260d02782c96512bd3c0e01c831d17d608bc12888e5190a0fa447d4f0190ea195c32c8be50e7e14e42b3814f0a323bfe4b688f697bf182c2d58bdf10e93bf621e83771df708d460a4ef990f62b1277bc3050712118a77ac3b111413bce1bb8ba282f30f7c1a183c31c5211940bc80a9034a056c0688eef9222248a771c9d314b22bdc7658b4694970e4444542d98772292c16c8b4515322acc58b8b25063a16cc7718b4310ea3bbc57a843307120f7c642846304a20d74778c87b15953bbe4e78a551d962cfc39e8eed90ee2cf2771ca4d15310b661dc8a4b05b23b8c55e8b59149a2a8a771cee3163e2a4c5268aac9dc73b8c5448abb144232ea771cee31dd22a545268b2c9dd7110421f8b989dd30c74773c5b310e93b8e39b8ee3146226ac5508a9d1d963b9674b8e829dc727f47718a4d15f93b8e39b8a4d1db7277c5328ecb16a129361c88e8285b316f474982d913862c8454989c11492291c5038b13155a2c544fe8217063a2bbc7658b1b0e6e21d42dd85b910f62b1421e837706ba0d7c6428345045a0fa41f388e511be23ec486867701a2046c090870c85b316f416c89c51416271c54a8a4d155e2cbc4fe8217063a2bc47658b290e6e21d42da85b710f62b1c21e837706ba0d7c6428345045a03dc1f48eaf81a2239c48942d98b660b647578ee49d9f360c5a64eaf8b66) (ReplayFast.packedGroup 6 0x1a44776891f11ed3d8e54b83eb16723d461c88f7116613c6606683469ddb0c747bd8343018a056a6a3c071087a351c25c8edf90f62b2276eca1116613a7637085f69c5b21e477c4d479a8e12e454b4d47887a16f425c8ac916720e444408e2c988f09fc1e344b98d12354216cc90309722de2038c3b905b201c454489af146a2af46a38aab0d4636ac45c88b51576365c5548d7d0f261e546238ab89b2f1a8c45a88b91ea236a26a3cabd15622a2474e8abb1dba2acc6a38f8f1b2e375e554837d08a9365e51a89af18b6317c76487cb15722adc4058eed04b221026a3cf930c1616ac7c78f951ec62aa451989f3135a0ee46a388071b2e083c10a8edf15720c1440a880b08c611a455b83e3039a375c73d870a9dbf28d44d78edf116e22d43398ba10e160afc78c4edf946627cc51a89ad135e1f2c3f78c1f156e05dc39b8cad0eb621d447b84bb1dbd365e6cb8ab91f1720347c54d478b5617dc5548a3313e626b41dc8d471572365c10782151f3e22dc45a83dd0ce61194231870b1b4207340e882f90ad212f45cc4f9f946627cc51a89ad135e1f2c3f78c1f156e05dc39b8cad0f6223dc3ad8875093a3b7e19588de9a8f0c146a38db09b2f365c45a87cb0fde3b7a6cbca35135e19cc354870b183e163c45b879f1b2d3d8e51a89af18b6317c7648eed0f962ae455b880b108209447b14f9d9572203455a4f9781da0d7a7cac6d11f2721e45564f8f8f0e3e2e43b8ab49f07074c2324f63982a115274ecab11d3a2a2225cc8f7097223827abc73b0e722382776ca35135e2acc62d8ec90f963b7e6b98ab685bb1b44679407185b201c459d8a9705ba3aee57989fd16610b7652889cb1662085c62f8c5b1d922cdc3e58b350f2235ca038cf5700e20b7209fc433027d363e2d58cf0840f081c14a42dd95460b741c88f6316b12f9e10b8b4485bb2a8c7a48b5910f22c842d5860b13c2299c5138f43168901c67ab807105b104fe1ef8e2880e301c409f82dd146226ac5508e971532185c62f86359a562a7a16ec13f06e601c41bb839107122b4c57e8eed1a722b4c79989451686298c5118a6513be277418e85ab0bf221d42fb87370e761ce45a8863505ba01e40d480f91d760f0c472868b0d0e3b7a31ac07b0c6a3aea16ecb4310ea1ce439a8a631446299456982dd17ce112c22685651b1d3cce36889449ddb2b4c18e842d088210fc69c82dc9d4f202c5a84d398b7a346a16ecad305ba2d0c5318a2314ca277c4408b1f0b5617dc43a87370e6a1ce45a88be70ad21c2c31ac6731d790b7653289df0d8a36a47538c5a827f01c409f86351e920b7204ac095013209aa68dc88116b50b765a18d1b0b7a0c7416e8b5b068a170443a87350b8f21f45a542dd9a36171a169c2d305ba098a2e3cb4314c6288c53289df13ba0c747a185c70689346e10b8f49168518d67a48aa08b8f21bc2e387610f96316a09fc0710c9618d409f4cc18b6203142e944b98b5e12e42e8494591022c7a31ac50b1e922bf2285cf091ef60c745f5843307be253c23183c3078232141a182f904ba07cc0628d3b02b6288c19fc923124a23944a28f8904fd04fe2858a8e80e33e0c03883770712106c7c183771a360c747c1813f06ee0cfc31a8eed1f4d18d645b88b50832330219fc217067e3e9c7c988b50c1619cc670413f871e0ddc69c813f0da218d47c982171dd93a9e4598ba10582123a31aca39145a18d4524413f86ee0e3c69c83731d4e22e41ee8f8b068e0304799809d013e28e4516813f029218d4076860919e629227c5c3771f393a9e1bb8d3918623a9c799cef11ddb1f2c7cf8f970eba1cdc4ce8b8510f62b3a753cc311f3e085c12f8eec9a7322dc45a8419186233065d0899d90f626ca038cf8300e233047c5899d0da23e5469c8f8f1f3e317c5c28f33101621e458d499d9f5a3e9c4ce8c311f5622e24cecf831f5a1f2c7cf831d17d60d147cb875d0ec621bc39b85cd1da23a9c4ce8b8514353e2e03883b91f523e0c6608fad190a0f741ef8f8b11713eb645b8fab87ba32127d4c05900b630c421088b89f4b203457b4bd982b62f6413f4f3390f22c72660c21700520c747d28f33088233027d2cfa71f2a1b447d24fa7939e29547cf8c5f170a2d044058b3e9f4b22d47ca86731f43182c2d585f700762f7a799c64b042e3ccc57a49a195f2202c57d40719f0601c436b86d11f4226827d1c73716353e461d883a714dd26867c98c8507ba22dc3e583df117230c47c586a9063a0d147848f7b17d63e5c3ae87371f4626744d08f909f471f2c62f8b85169e286c52d8f8c9f433e0c10b80710da23e4a7cfc6a918b93e5645b88b5083230c45d08f8f90f2270a20dc87b158101c67c1831d17d63c2420d806b00e211044a78f8f190a0d141ee88b9116e19cc61887cb1f163e445ef8f9390f22c5a7c8cf970eba1d8c43785cd1d4d3e3e220831d042e33047c78f9111720f741e181a906be3bc27c8c21718621aa47c98eed8f96273c62f8b8516822cfc420825119223bb27c7c8b518623e52660c217129e2bd220dc64b1f063ccc7bd831d17d6106c21e8f8f19823e74642834507ba22e445b86730d523e447cb8ef09f3b085c7784f95916e22d420c89cf17413e3e3258f331482309464283dd11723e2c45b4c25842e2bd220dc64b1f063ccc7bd831d17d63e541ee8c850686)))) (q (q (ReplayFast.packedGroup 6 0x2ad2746c3e51f0524ae5588a891ce22aec7468689146627cc4d688ab114e0f741f683ef125618647f2870d0e16151447b8a29154a0c8c1af8c15023608b479a85d2945326b451986890e1615145cb89790e1a071c6028aa9074e1244225844d1fd2159451485969fd328d400a8019002e264a7f2ce7115763e4e7ca8ab0925724ac3058f9292571a2445583ef07da30144538a33135a21e455686d10b5636842fc870d0a9223ac49581a703a93a362198aa9087a2a941d3842d0d1222ac1ee8491038e3a3276ec7e715653a363448879155a1b44305870c9ce33d2455840c7818e01c47f28edd07220ddc7388edd06ee031c0388e8d1fba3aa2746cedd072201c40638e8c9bdf1a246f74e8d9d1a354276ec0c700e23b747f2ca971fba2a5276ec0711fca3b727f3c67f1aa13f9606380711fba3f7a7f1cacb1fc321fc59e4fdf87d63dc459249e58a3225d402b89e500193f7633c8d50815f06a4057815a9fb71cd43c3875e9a8f06ac7cf45fd815202b41e3887505ae1ea2063cd470c9601c40638a970bfa3f6c1bb83911ce339c45644fdb949e27247ebc31d07d63544454854b1e123f3634a817f078517f621e8ac90bfa0e4473845fd887a2b242fe8e7190f62ce234ac69511d6260a2fecb0507d60c746a886731ec1031e6a3864b063a01c41f580c70bfa2a4451789a91f9a35446fe88a907860f04339868d029609b415288fb122224c47e88aa11ce229ac1bc8f7c9ce319042f185df10ee21ec43c8e710182035c335866f13023f5c1a34fd19d2a0e4c7e88fc19f82221a7ecc01713013f461528fd901a20d1c0f98fd09fb3001c05483471fa31d5c10e4c47988e3a527e6c9a9145e0c741f58dfd190a0d0c6a883c307820a8c0f980a90d1a23ec47f88eb1262251c492821d02b632ac03b827e8bfb0c741f585fd1f9a0ddc1c8838f1fa20f0c1e0826d0296192c18e83eb1aa237f445486730d1a0a947ea84d9094a21ec2f185df10ee21e47388a6f0182035c335866f068e268c7ebc58304161be4104808b049d129630486410c4e3b444d288fb11d6244449284a49fab277453188fb12222d0c10b8347015203427e9c017132d3f463688e2d1f9f3ccc5694fcd8bfa192c6fe8bfd1f9737f418e83eb1aa222a4339868d1e1235b45f58c8506860f0c1e0820d0182178c3048ed1172e23fc7cf8979128e01dc03c81a504fe1f3c7e64d6d9aa219cc18e83eb0da22fac7e28a471ada36427e2cdfd1f892ff67e5864b063a0fac6a888a90d1a3c247d78bfd17d632141a183c307822e5c47d88ff041a02a47cf89791222251c03b807903520694068827f06be1f3c569861d1f992ff67e289dd17fa26c27e5c64b063a0fac6a888a90d1a3c247d78fcb17d632141a18a1107860f045cb88f711d608340548f9f12f224dc489807700f20694068827f0f9e3f3430e8b429f9b165c3884fcb8da23f147e4c881138117f67df8fc906ee3be2252cfa701a2056c1a381a9041a17f42fc84a511c93f265088b069f8b1b5c18e83eb1aa21a347cf83c29db33b640684fbf87d62c3c1c88f71160d031e6a38071087a031c5458fbf10f62a827dfc43d15163f141c98fc1087a10cc21f8441121f2a2c62389ef135228bc18e83eb1aa237f4454868d11022a4c7de890f172e0abc7df40b38bfa17dc05980fe988f1b446234fc5887a2a2c4458fc18c22311e4408a92818f351c03880c7188e3f0421e838f09b20dcc43d8a6f0c8238b445088771f8a2b327e3c0c1068d3f163c0843d071e29bc3208a37136210fc220831d07d635446fe86730d1a178c0608fc5068e084c1298b970ee2134c5bc4fc5901a3f0e3cf8ad09f7f0d1c7df80d09f8310f477c4fbf814e16dc2fc4fbd923224a45bc81d50e221b3c2b485b701fe17f2623c0711a8e031c1c78391188d3ede3048fb716853eee188886c9f73205c5a54c4794c6277421f831d07d635446fe88a90d1a2d0c10b8cab0fd223ac47b8913126e0d1c06880070152311a7dbc217068e3ed606085e29f630e4421e8ad3086610fc220831d07d635446fe88a90d1a3ec27d9c213068d3ec61c8838f14c6288c4ee8881163e3ec410b87e9068e2e5c475892916f2244c0ea80d10b6e1b3a7d8c3911685031e06380029df321ec56140c7887a031c47cc87b146d031e21e864b11f213641f5831d0686030c06380c114223c246428beb087e10f42208d5111521a347cf8fad078e2fac063868d11ee24dc339820d0f5221d42da8901960e364477c48f98c9623e2313c6270c8229da47cc3eb190a083418e83431e122fac21f84411aa237f4454868d1f3e23dc4758937122603440568875078e1ea63d5827e89b321ec4fb4003887e110418e83eb1aa237f445486730d1a3ebc5f58c851e120d0c508820d172e23fc47580c112ce244c7d886090dfe1c1c3d4861d01a200240568875000613645bc47a98bc62c3a26cc8890c221e3426c890111f21ea42bb4fb19422222c5a14faf87d63dc45294fad990a3c247d5c20d17153e9e2db80af0bf13e7e18e8f09068623ac054892502b53d8e0ea86ce9a8f0c7403883eb1a8e12e44e48a4f1ec63e9c03b8f9e9f5306b41e14fa79ec62a5c3258fa706ee3b7a7d3ca4f13923e3a7cfc879162a16ac43a8d5111520f0434886930f5607fc15288ff128e09fa7c7c31d07d63dec7848d510786) (q (ReplayFast.packedGroup 6 0x2a8418e8b1f0b5617dc6798875094e08ac49080af073a0f9c10983c7068e09cc471439d9e9e075216cc0c700e2046c5878a2313ba2a8418e8f7b05b23f9459685ad0cea3cf475b887485b3031c038811b15420c7428586d1163e0b6468d8ad310fa10f47fc835c85b301c4063811b15422c3c2858a631446277416c839d15a50b6636a86d71ef63c2418e843d06ba08b41188b791e9e330416c450b95422c3c2858b4b1dfa2b4c4408b1f16b6298c51189dd0b563d0c5a1450b95422c3c18e89150a1621f45ad450b961e2a843b2864b0a163dec7848a631446277418e887d163e25162d58f430b5617dc5ef88751e9e129c11549158196261208dc11b15463d2c588411b82362a4469d861711163d8474b411b8722292c30b8f40818f0c741dc80c70d8a1b2c368811b15422d645968b1f1f9e0e3c7fb411b9e2e384406386d10d961b1418e83b91e1e311c5358a951fe62a4a063c0c7122a2a845ac8b2d02362d2c77e8ad3063a251464ac87517e31cd45a149458b66251208dc11b15422fc443e8b1e97e32fc464a4eb78cb23ce432b4c95965a16cc64a4eb38cf6401a73ecb511b731cdc5a14c95863a21d45428a2313ba3e343398f3a97e30ddc43f8ad284cf33ac5a8422b9252259c26b80791ec50756386870b034e07542c98eb682372cb453189dd15420c74038838f1e1204fc57e88c716aa08ac5a5878b023618245f886731ed60d140618129024e099c135870f1e02164c2dc8f0282370c741c78a291e122d54406811b0f16046453189dd0c4a2fc43398e7d0e1608cc6dc8f0082372d543c5811914c6288c4ee8b1f144a16cc2fc887501e203d43a0873f0236237c17d88f70b26210a115cb5515422cb43b28e4510fa2d541c78f091452046451189dd063a2c7c51285b30bf221d42fb80f101ea129c08d807b05f63acc106822b04c5046e5aa838f0232298c51189dd1cfa39ec33b871111ee046c64a88de922b245478bcf69154524560638e110b7a01c47878a95122a3c5c54d87891f823caa78bcd591e2d245618e8a9f118e2a3c74b843307be322c1e183c108c60d0c153814f02ae0b3418480d1122a254278bc8870c2221f45494f0f80e20e4452588890c221e4c3c687951e2e3f8443e8acd169210f44638f0f15ed3c5e3ca83911ff63fc42cac3df1e2d031e7b9831d00e21a8c0638aa10b2a2a148048ad306ee3e32804c071018e16f43258aa10b8e2bf44638b550b2a2a14351887f16961e2c31f8bf18bbe12dc5f88b429f1b18fc2f180c1130b35fc5a145c7871205e22cac071018e2a842ca888115a63bf42e3459580e2031c2de864b15420e3c0bc8afd118e3c2451481190d462e4418e8b1f144a26142ca8b4b10fe2b4c21e8ba48b2b2d547848a63144629944ee831d0f1620342ca8f8d0f9622ec1ee8bf9078614dc7cf498596aa046453189dd00ee072c73e87110b2626122caca6313ba16f421f8e7d130a151c2a58f6f1685031e32585bd018e165454988811d2a3cac0bc8a8f118e21f45af45958c2216544438a8f1ec3231c54f8d598f1e2a62063ce110d462e4432585bd063a0e4452581791ec2222430483dd0f261e542f188bb018e03846ac8c1f1681401e0a78658a00b196429e865ea00706f433750018e22150c3864fff8a121f027fec18f0176039a7fdcaef118e2c727e7c6cb165a1b4458f86c51f9e2a141bb8ff38c523fca7fcc23516953fde3128ff29feb2b044638ad09fe310cc7f84ff38d462e442ef85e30cd619a4060818f017605bc25885510686023403f83dd0a622e1445d4ff1887a3fbc4638aef110239726fbc31d1bed3fbe568888116393f963658a9516063d2c5964df787d237da7cacb79127e09fa75cc27f07913256106834494530c741f48c94873b292c79940c7950e29cc4638a8280e301c40638a8915620e7455786791d7224aa1cec0c700e20e745558a3313e626b45588a890c9628a475c868d0d1e3e5443d8aa5064610f47f68b9711ee247c49b8fe507060d7c60a80f301de02bc116823107860f2446f8b79114a09fc3a1881b0a221ec27f2c323087a3fb4536864110f23f945564fed87da22a47f5c2a507813f96536843d06461a3c3468a3313e626b45cb88f7123e24dc7f688a110ee1e0455a823506ca324407e80af1fca0f242f98feb10421dc27f6c32306e60ec41af8aa9015e312a7f2c68d135a28cc34788f7126e247c5cb8979125210f419189f3114221dc3c08ab5046a0d741b28c9106fa02bc0ea83c307921c444528feb00f63f942cb4feb96f209fc40f8dca9fcb20547c64edd888210fc5bc4eb99156229c60283dd07da0fbc5548f951d7221e455686130e1a071c76e887b154a0c8c7c9c38317493b76216843d09220e9c5524eb9946626b443d8879154a2ab443b8323087a2ad411a836501fa3ae42f788750e6a2aca75cc70d0e1607542a28eb693d31fa44f44e8d88663a32514c0c712572aec544892b110e222474a895991022882495c79315650e765588689151224ac7f28abb073a18641c18aa51156229c7c983dd07da0fbc514439d9fca2aec4958ab10d1228cc4d68a89073a2a941be88ab114e0fb41f78879155a1b4430585ab1b4217e4386854901fa3ae21cec689146626b41ac88ab114e30141f683ef073a3b745cb89589fcb24ac5588a891d2a185c443878d10fe) (ReplayFast.packedGroup 6 0x21126b6c39503a611a26a3c741045e1db2495c003125530960e980d097fb16b42e84bef8c4a177a3d4c0a702011c0631485e2827f1a8c2f1400380e2000c0978a97027e233475d464d83fe1ea2252cd51067f0c7432683c284e70fac18e86fe82f323fc4a383eb063a0cfa09fc00300e204bc09f8b3716760fac45487dd166104fe54b83b9118622fc57983df07122fba097c13f025e09cc097813f000601c47ee84a5153e233454785bd02f1171e2a8866e894b0fac25244b987d62a7c252c8a90fba2a62097c13f000601c409784a5119a12e47ee85c715d91bfe1c78c74894b0fac6a888a90d122c343ee8b06867f2f5c6a38eac825f04fc001812f0b7a0fac18e833f1fba171c5398d510c8219cc2f180c1184a0d1a19fc38f067e3f747e5433f88660e3c5088af485b316d42fb412f800604fc03882d9025e21e4749412f8d96233409784a517fa0cfc1bb8d6c867f0cfc6a843e7800e02a41f3827e867f1b4431387030dfe0cfc36a86d707d60c74339868d0d1e1c042f180c11c6e0d0c1a38259108538de1f5881516f222a43f287dd139a2e5a5fec6d10d96276452f8fef06ee3f12252c6d10c4e10f437f84a51aa1253e18087e510811c1e0138029068d1c0e3c5890e8dff27dc4408a06894b10f4368868f067e1b544a78edc867f28dc115c881148d04be365838f1ada35441c781190da21b5436286730d1a1bfc381812f067e12941158a06894b2ff476e433f8456291a16cc13f05b238dc0388003027e0b644668fdd16550b660018071119a117409f83eb05b2354445486731d6e1f7450983eb11521f743f28d510d1a19cc6fe864b0b7a0c7419f8fcb07860ddc25285e301820d1c014825f04a609641068fe3101a1dc43b688430e7e026c2c8870711f625a44728fa709a90cfe1f588a90fca3544339868d1bfa10f473f843f087a11041f5831d1daa178c0608343068e00a412c8ed704be210c409880d067d3b5e04d8e7a9dab18243208ed11f7a26945cb4eb7863a2a0c32085e301820d1c10b8b409d5b0f1c106827e929f19cc34685e3129e03041f38b969cff0fac45487dd188f2b2c4408b16929f3f244d8490f90ee21ec566433f887e110443b89d114ae240c59e83eb1aa237f4454868d0fd223da16cc64b000601c4466813f07d60c741c78dfd17ae2fac1a18f091aa23f2c454820d0182030c339868d088210fc2f18d910c123b447cf88f7078e24dc3d4827f10ea1f3c50f8b1d0b6a3eb209fc00300e20b64551833f15223e14461831d027e2a542d688751d5a2a6209fca8f086604fc18e83df07820f0c4f789a90c963a841ef831d0c1616ac2fb8fa719e621d425381a903fe23844728919124603fc1ba8eec867f16f416c807100062a8c4618a8f13de26a409f833f152a3df418e83df08660f0c0ab814f07820dd46528c8506860b540fb82a3121d0cfe2de864b02f33dfc0bc42d9800601c416c833f1ebd142e2d585f6867f230c45f833f073a34cc18e8aed15e226e44ff86cb0b5a19d443a8c811d66195c32c815702aa3cdc57a439d95f627f45a0433f8c960e7419f8d3315da142c3688f9a8a17142c4a2c3770835142e7bd8f0913fe28fc4dc831d10f62b0477e8af710fa2bbc3058944867f0c745868a1f13b22bec21983df0712253c2318343190a0f0c1e08f0905f202a4106833f1dd90e7618e838f027e2bb4065839c85b3000c28582d91ebd2ff61c78a291e122e5a16cc5bd000601c446188bf05b22ff46238d33886632561ef8ef6988f230c43d8ac11dfa3b525fec31d1656287c4ec8afb08660f7c1c4846508c60d0c64283c307823c240e882f901520834487c0d1121a24dc46f8f1d04fd0b660388003117e230c08c813f14822bec01a82d9101a3b5216cc13f071e221418e863d05b21e043ce8c4685b304fc57d838f063a0b645fe87cb121e311e57b8af5042e1cd46994bfd907e163c28384b717f9243e09f8af10d960e3c57a8217190a0f7445d887d0ce62bbc3098ee11dd10b6616c8afa8af715ec2d4450b80060c74487850b10f62b541bb835d046a3b5a285c64b000616f418e8071118622fc35185c715f60b642858a730c82178c2ef80c1096e30941a383dd11761f2c5fecf6f15e9142e18e863d071e1a8c28543e7863a0f9c7d9490f80e2000c21e890f1eb92f9e5f38c84921f230c471c87b1cb9142e2f180c1073b30941a242d98f222bd2115cd911ffa19aa08dc5810a61031e80186688007031c08d8003161e12e459c400382362a84063800316720e3c2de83eb063a35446fe868d04563fb47ea83c28457046c0638aa1000635443398b3907d616f418e8fb71f61000e59c800309722c3a001cb391542000c7ee8b2c8237031c1f5811b1ea22a5a08dc0c702360e44115827389722a42115c11b00e2031c45188d708ba16f41c889a9145e0dec1c98e9507d60c746a88dfd11521a341158fed07860f0447d891112623f42115c5bd088210fc4408e7f121d046e06383eb17ae222445487571532031c7a48fbf018e354433c8fdf000737f42de800317f9031e7aa8071018e046c5508b5905b20ddc1c4838f15a62bf44638f3316aa2c3c115831d1696220458f85ab192908ae5878a2313ba2a8418e822b165a16b433a8f3b10e908ae3b2864b10fa2d6c58f8b0f04561a2c0668ce084572c3c5318a2313ba))) (q (q (ReplayFast.packedGroup 6 0x1cc16a8f9f1f5a305432888750e7e243a094c047108502ce790843f087a0fac18e8d51115239fc3f187cf09b230ec47c80b30d0a3c9c47f88f71026251c381890f1a8e09fc1e3811d82ae194446f873f10e902ce21e83eb115223e461d84d90f9e1f8c73f8d51023a10fc22080b30d263d5447588ff124a251c409831d0e06243c6a3827f078e056c062834704a609643b88569108502ce47c8c3b09b20c7437e8695031205fc381890f101a0d1c6a383c71f2a0964106825f071e221418e86fd10260f1c421827f0ad2251c48e896f0c4202cc7a1411d887a23e41f588a90f9e1f8c6a886731cfe10f45088c3b09b210fc18e8df71dd623ac47d88ff1026244c49d894717ae0d0c0bc820d018217f433f88e501a216e42878875094e1cfc2bb8241107620f41348129023a17ec4804f2187d60c7437e8a1f13b2297c7c28d5111523fb41e083c31e420ddc1324f2182fe152c47f898f11f60fac18e8a1117ae0d0c3f5820d01521eac4728f211f121a527c2c43d04c93dfe15f83149ef71bfc7af4f738dc22c7a7b4c637161d12961f584a49ec73ea47c74f618c12292a7afc645150938fe0f28d96873b049c71f839c9eab1a4c3488eea9c7f38fc1c883eb11521f745a14f278d061a147754e3f8772353c71f439d873a2d526cbc3a51e4d0e761c883eb1ee22d02093c231024e0e746cb8aa29d4307943964d97863a365c54783df1d42191c31c8a6b15223d461c58c749d43365c5478f7f1d422a7c6cb8a8f07be10cc18e83c3078227bc37e8343190a119423180c102f602a40f982a3034a0bf42ca8a910b56032c43a81d711ba21ec4938a8b121208fc6524d97863a0ee475088c1135628c478c8a9d10ee2a6c6cb8be51e9716ac5484f4386ee38b27a0c9ed15a13cee16384209d773aec5bc4efd8d32178a699c7911e7524b62668bf6873b049c118892d073a2d5c6998afe873b190c1ce8d331376230438a8af5042e1e4443d8ac106ee3cec6428af907ba381435988b8925b049c118892d1dfa3d7a79dc21719d53ce62d68be49dfb233c32188770e2a21ec79c82170f223cec78c8d250eba1f345a38efd159d3cee4e98efd13653ce659e8eed9dfa2b2a496c87716923bf4132c87b15a1049e11886fd04ca2a8454f8eed151e3a5c21983df063a322c1a18b7311160f041e1846503e60a8c0bd81a5024e08740eb892d12653bb61328aa31dda2a82787c60d110d3bb654f831d04623bb45498f0f15222a643c78f39153a1cdc43a8ca10b7e221a79cc8c9135628c478ccebd0d663c62787c8c9135628c43568bef1d962a6425b8ca115393bb618e83b91b2e2a443068d2b1531365e46489ab1462365c7658a95153a16cc43a873715313b5604d80991085025604a8dd7842e294a689c1e5074a124238ac7151bad31460178033137e1ab42f44715813e028c38a87328b2b1ab42f1426783ca18bc689426584ca3bdc1338b551dda2bf2133cef71a9e3bdc57d84330b2a35f2132ced5063a08c41dc82650d8a3c3c49589df14ca2d6479c8b1f0c5631445a18e45042e3c641334f3994ca277c36286d9165a1a746cb8b43161e085c79d86451e713cee10b872d03ca3ce6542838f1a3d3c6675e8e05083236926ebc09f01461cc24e3cc51001e271c34e8f190cd607740b74db98d5a22e248ac03b006e17ea132ced51e1e375c18e8231122a24ac54281e50c8a36e458f8f39161e3c6459685ad04c93c6634e86e50e5936e6118892b07720c746dc8b0f0b562a14322826584ca21d278bc0471e13015c4be4c698cbe195c0ab814f0cfa2e2a132ca8503ca298c5118a6513be277418e86fd1686391410b87390e6a1cec7898f0906ee0fa478b8b9711ee23c449c897911be00940628c6905ee0994120807b008e3aea78bc29f06021f846d288450b1e1cca1f4c31d07d23c62784c31d1e123dec1a28b93972623da789c4bd0fbe3dba48ac31d04620ee41c78f131e1228a478b8b1f1e7224545874f398d5a2fbc76d8b431c8a12dc79bc7371e671f343ad4f1794c6288c4ee838f1b722c3c065860f190616ac67983450baa21d4078820d0942151c5c54db994ca277c76d8d97165a16cc6dc88749e270e3c6a74f0f96aa0e44444879316813c0e4408ac09e0319f42e84eed88663bb276aced504613bde1c8838915f93bb61ef8f109dd327f45924ee1819635fa76bc0cb0ba93b5676a8dd711923b5c1c8888907221e542ca4ed795fa0f7c789459596aa165457d4ed58866375c4648afd1d2e353c57d4dd796b22d5c495c3911a9d08c60388003046224ac6eb8ab11daa2a22746c3951d193b564668aa9180a1a24555868d0ce60f944548eb7086628cc4d6863d1566177c3f484b7172e3b5443b8ab50f0e1cd47ed876d04a2094c2314ed5886628cc4f98877156a207c4108fdb16f20734232825908cd3aee40a82fb10853ade3478ead87de22aa6ebc23100062ae44958dd7151139fe1f68e7b8fca22a271bc87d1559375e73f8f8b10ee2ad46628ab29aef35dc6794cc598521f746628bce8463000c0388abd1256230c45f8ab915122aa45588dd7046133963398ce4846310cc544830508d2073423183e107c635b451989f3135a38dc73f88430b2639ec5cb88f1004a09a41188233121d39fe3c88ab29c6f28cc4f989ad151220544098b791dae2acc5cb87910fbe) (ReplayFast.packedGroup 6 0x44007901d0c5a191c4e18ba513154076467843d203a004c008800f0762262c80d832310f2407e5d289c2a03b22843cf8127865e049a25cc02f005a12e280dc02f005a0dcc1bc837b134e277c80cc647097138364db80130022003c4e58e0d13262e446a84e0d805e004c008800f006240341a9899706e60eac706898aa02f127428b50158f1e34ea4adc0fd0bf10ffe475895b07fd403601780312019404e0178031082e0d52808c37306f6403e37a89aea01b0eb41a9500b88020f4a804c2e7062933660098011001e19cc34e8cd912e5401e017802d03ca19140a050038c1a33820c1c4690306118a2a1c5410a8633b27fdc18b030e33827fcc8c911713fde14887c29723004c008800f0ce61a245c889e28247071c076802f005a18240918141134d1d3e3a788a69fe7173c1a2474f90ea1d3c2e84ff19116265a7f7c8f100493f961c889aa9fc73cd4497821a9b7b0f946de4fe18e721cec46f4fd19fa2273a7efc23504c53f2e7e580209faf085c7eac3f506813f466bf89809f9f0fd41a149f5860a27d24e9c79d13a53f2e4c289889f9316ac67b4fc58c1e1b646784fc1846a30a22bdc7ef0f810186019802d00c2140c2bd85069907182c6414fbf8c7a36627dec98500413ede25e8fb389762e2a7d8c7dd139d3ebe34488aa9f53182c6c74f9f8b0619ba7cac1b703d535ce10c8d729f1f0ebc7c6c0e306a13e2e032806310053e161ee83549ef71e7c2834f7189a2134c5bd4f69883a107c0344bd1916e22d420e841f17a13d8e20784111b4e01a42af88b49ec336ac35188b9116a103c208855f00d13b5e2d5860f1dad3d7e2d385049eab12bc2734f4385760f62793c3d507b60ae42154f2187aa0ae41ed4ef983621caa775c2d503ee09f275dc3d507b20bac6ff4ea987ea0e2410b8d128adb1e443ee83050ada2112716c7911ca915b63ee8e2d0ada36c2716c8a9114e0fe41fb85431e2d344e3ae8cc590e20d02620c1b703cd30ee1d183a114492fb629d84be97cf294400b801513312e261088b88979b0fec5cac7e91151292e39d831f10e9261640687830e6a1f745e7875b17ea30a466288a711523b5442082ad03e2151c167818b172e23fc4a58933060e2dfc10d496f8756242a480c1b90221238e0618321068520ee73b8bcc8c431cf45ca427389922fba12fc25f046209cc7b086211ebd1d1e00b8019007d18861f5831d0dfe3da2211c6450c6e29d2139c12704620ee412f88a304e6108c46883eb087a10b43a3891d0c422b4a3a3c12704620ee412f88a304e6108c46883eb087a10b456586218e8e18844b747478772097c451827311c6108a25cc1e5029109ce3a3825f07d610cc21e842d024e08c413984b9123a20ea25ccaf511a212e241dcafd11a220ea3a3c23112021d1a4b7ca8514fa24761c88f709203182431b8a4b161d1d1e12f83eb08661d1c77b89008e8f049c11888d104be0fac219843d085a238c25c87471ee1238e118812711a21c5412f8119006a169c1c78a111686222444587810f1a18542828b3d09ca2c5a41dcad31a262a123a3c373072212440f28a848e0700bc01985e884bf049c118825f0e0610f47ae47038e8e10f4381843d18a23be441d88e292033dc457a483b91961c545ff47478c86238c46588770e2a10f418e887b13662b3462f8f191d523ce456747038c723be212fc1270462097c381874716b218dc58881290c8a2a1a3a3c3dd08660c747b08afd0e8e20ea41ec79b10c520ee7bd8b0e8e8f29944ef8bfe8e0718243818a4b16b11c0e219843d085a0c747b08afd0c6e1c0c58747078db22c5a12fc433087a10b4093831d0462097c25289df14ca2d6457e88c50e060f745fc86b10b4a1ccc0f286ff15091c0e56988c51a262a14065838f130918860f283a5092a0afc214819f0bfb169c399450f8b4a1cca26cc8c5116912e657a8acb1a2629f2252cf0b072210f4444878d1fc50f9e2d6865884bf10cc093825f13be29945ac8b0f17fe2bf21cec5a70e51097e1c881270462097c7b88b0707223dc4219812704620e741c88be6873b2314628871517fe2bd219fc31110d1097e1c88433087a10b41ee8a4b11121e043c68793067e291412f8b09023218542d3803518922c0219fc33f0d5a2d1219fc1f51689097e5888a7515862bb44628d1283eb231445c4127824e01cc25c417983e60a8c13f41298c363102059c1f5043901ce0938231073a01cc790817901660ddc61d88f907d636f4059837709b20cfc1f5831d0dfa35444548e7f094a1a4434987cf11d6015c5cb88f7124a25f471686e30dc216ac5bc881505f621d41e083c304be056c00487470f1604a219fcc3b067e09a4487433f8dfa0fac18e8d51115239fc25283c30fc605fc34a40b39f5e02cc6a88bed07d619fc18e8f6281672fb47d780b284d31e2c4068ed481671bf405941799e420fac45487dd087a3bc208ec43315e902ce1f58d51067e3f5a039c3eb063a1bf479080b30e0e35444548e7f07820f0c3f187dd0f9e05fc52988eb11fe2e5c47b8073124a251c4bc837709b2047433f817904be09fc79a807710ea056c00487470f16011c75d425f841a07fc1a385c510e905e603c807b07ce056a08ec37709b205fc52988f7063a1bf448786950f1620346a3811c80e70c741f5834301522f5c106817f0e0e23fc4a3827f00ee)) (q (ReplayFast.packedGroup 6 0x1c0e3818fe50e251c0e4e780130022003c38189971e4626027c2c82f1fed3e0e3f483f711513a6646d88b69b33212c39749df8f26223a4e5c3f104320d224e1c0f5138510c60aa8431035d270e36d8cf2937f1244246885f11a526ae2d989aa9377167c43149b3887210ec5cc49ab8db217e24cec5b30d8e17e237ac6f50e27277c381c02d06b2267237ac9ab1976273a2e5c669073b162c3e0412f9316186c09742db85b60e722b5c1f903e20d021cec2cf08c5018619385b110e900ce389856b0b2d00c60538b8a805b004c008800f005a40444cb402f84520d8a016c061137626cc21b8013001e004401689af005e00c41a983af13160d541ee80330dea0e744f3862d1f06272a1cec39d00661b4432189ca873b01844dd89b3086e004c0078011005a26bc017803106a60ebc4c5835507ba00cc30486f508ca074c4e5862d0c72270c6c789be8067003c0088013005a26bc4d98033064625fc6cc899b005e00c41ce83550b96340a1cec00f0022004c01689af136600cc191897f1b32266c017803106aa0f741ce80211f6222a21cec02d135e00bc018835507ba26cc0078011002600cc191897f1b32266c455802d135e00bc018835300c226ec4d98437001e00440098033064625fc6cc899b0dea19cc38189bf0cfe25cc80889df075e232c43b89811316262411a839d0dca269c4e14d99805e00c45c8c40d06a9269e07b8362806701844dd89b3086e00cc37ac02d135e0dcc37a412f9b32278a091c67f115500ce4d9835f00660d7202fc5ad0cfe174a019c0130022003c01981231fe226cc0098011001e3a644c04033805a26bc03089bb005e00c47c28464805b01844dd89b3086e00b43048061137626cc1ba80130022003c7f88033204100b64d9812f0066269c18d806113760dd402f802f005a0d7c0768b9102813c1e1f88f069f7f0fc41a082a708c52e460e381eb036a06c403089bb13660dd40098011001e11945c883dd1f7d3f4631485e49f971a2463b4f9785220f6a1dac931043904be03089bb136610dc18d83751f2e00cc4d3800f0026004409789e70c5e00bc01683b502893efe1ea897e876b003c009801100c204bc4f3832f10f20ed27d5c2910f913e6617984589ef30fd421b831b06ea0d041ae82511c1904be0978061137626cc21b80130022003c4c0831b06ea0d7474cc2351f3138361fa846299b30a5c1ec4c8f86360dd421a80fd06bd31d61098faa98a30fcc7bc412f802600440078997025e26fc30689b300c226ec1ba888a97230dd42178c8e825f00cc4d380130022003c2de863b203e266c381867300c231dc4dd412b8366045a019c00f0022004c0198997025604a44df412b80c226ec4d984370b7a04ac4e580130022003c0198997136601844dd837517920fd4445899b0c123142095c0130022003c0198e11132d00ce4d98061137610dc019407187ea31d2019c0611376003c008801300e2266c1fa80331396074c4d9837508c901c60078013002201c443c89e680e300cc4e589b300260044007861300e2278c09789730b661b1c6784071936603dc30980611376074c1ba80cb025500ce4d9831b00c226ec1ba80331c1a032c1a18879138600cc706860f019601844dd8cd900e100ce32180611376003c0088013133600cc3398c76806701844dd83f513660c6c1ba8033005e17a463a89be80e3004c008800f07ba0fd44cd88c1117101864d980130022003c01880711722277c6a58993063601844cd840711863a647068cdb12e616b48064e9980e2003c008801300c2266c5c889df0062352c4c989b3006600bc74c9023131617941bc831b0026004400789bf01963f4274cc9cb0022003c009901b0c12408436880130022003c07b84b913c604bc74c897280c3004400780131722277c0308fbf13c5274e3ce8fca80c301844e744b98da23ea2030cb9113be40a44d383b1002600440078649097240ac0108061130a274a815c8cd0f3e2282814c9b30022003c009803100e22e444ef8d4b13262f544c050138c8622825eac0cb17a92e46038802f00622e444d7840106a92e464d980130022003c5c850079036240a5c8c9811722273a73dc95f11de009406584be97231e4c6e249c78fce3dbc2a388a6936f0fec73d45cb9722272a097c033005e1a8c2f34071936626dc2e58071138e269c0098011001e265c4cd901313260dec0978f49200e272a813c60d1115401e008800f0026404c4c9837b087a0c8c1af80ed200d04be008800f0026404c4c9901f025e272a80fc00f002600444f1863b18a1271e0098011001e265c4cd843d06460e1c81389e3138e272c6288623203d409e00780110026266c80980130022003c4cb81291325271e0098011001e404c708899280e3004400780130b96266c80988c31366271c03889b6a04b10f41918ba4a04700bc016800f076221e40a4814503b2045a810c649134d406e31889e6938f26dc19189c7201b21d44e787351f3112e61d884b8938f383446180130022003c2d585ad13ce25cc31686e5138d38360098011001e278c31c8c508b9726dc4d98e0d0b9626bc808900d13bd40464d990112035407634888a6a037004c008800f111226043c989ce8b970c8c0098011001e0fac80d901d132e222c1a18d510c12004c008800f0ce6172c38189e2a03b406c21e83230026) (ReplayFast.packedGroup 6 0x1c24234410f80b228e4518805b08ba028c050805d84ce219c434879f11ad016e5348a3914620df402d805d100a200c08f810f14c9047e51c8a310f962dfc51a826700fe020422e84590146028408f87158f3e21aa08fc07f0102020c02c8a510f963754763811f11520f741f28dc71479099e403882314b2089639a87871a29047e1128895023d089661880590a5a19a443c8cf4823f01645288225140a280452288790182276c524410f80b22944444888b0f0a18446c58a5881271fbc45a40598126267c37e8be314d2047c02c8a65119e232c5208a6114aa15b45184059813e043c0518059148a18dc395809d00fe020c67e86fb0e2a350c6ab8a411472099c63e471580b2291431b810f013e028c395808300fe33f437d8a550e2a13946cf8a588e2b01645228637014602746b185048c070c6c1a1411f80b2291431b8714821f01645228699021d016602c811f0146027c040807f010616ac2d68a4917ba3b1c31786e50e55016608f86450c060164520811f17c629a404f809d010201fc0418715119e23445328a611a622f7467e8ec70cfe174c0608d4d0291180e02c8a4117c629a408f80a3013e020403f80830c121c5446788d114ca29846988d2f14921cac67e8ec71a5219fc2d68de90c05016608f864500b133561fc8c498d2622aa02cc05914ca34c45248cf91892345a301c0a3013e02740a481470182180c7a984fe80b3047c5f18a690b7a191c02c83af10f221ec8394059810201fc0418fe900b20ea451c8f791461016604f809d00b205240a380b901d531266248a490c1a356c4454c49823e028c04e862f19f222243c08c4898f30e041b14bd185fa2f42316c657114e1424693411f8c5a028c04f8d0918f21cbc36287150b5628b430785f90bee133432185ab145a183c051809d14ca222c443811f0f02339a63ccbe314d218b46848a2d0c1e028404f86731862299466a888b18f222aa6bac87b08b134b61bf831b213534265168d0914c2232c4688d2d14c934263168a2d0c1e34243c0888714ca1e7452a908114b1342631685ab145a183c051809d1a122994618864320f235d2316ca49213e29943168a549a4f1f2c3e0462d8c5a232c53090811a4d42863ee9082a13f28b430d8c7d111542761f288a898ff03a41aa4c7d98fa28b25f1cbe3118231fc532509b886e2e92651c52d0cd12f8e38a909b14ca2f8c84d8a6519461c5284dc6430e2931fe4628c7ea12334ac5304cfd8146027c67e872a98ff31fc52a4cfd8dca424263fca610f1e31fc4648a410f1e426a67cc38119fa0e6467c509b911234c41c08cfd073233e452450998f0a34ea84bc1cb0e1942564638c1ca1270aac23150919a622922847c16d07b134be0878bdd0c221834697508d8fce229a845c7d30eb942266688a649e133c242cb508792f2165a842c7dd0eb5420e33f88a6a10323044c28a68a0ff05b4337462d8c5a1c52839c09f013a01fc83d4d319a6241ca83ec31b1f9d0cb6473832ca0f705240a380b9022d41e6051809f0d8a1b443958a50a0ef038c2f150758ebe21c41a25073813e0274040807f0106222444383730c1a18545228a2d0292038c7f48391146141c62828f550a0d41be1cf8350a0db0f9455f506b881a0f4a834c7cd0f6128664398a18a0cf0a4c3e3506186a60d3c0cd9060a0cb0d3c831c409081601a2830c2c700d12e6e3dc82c517361ffa82fc3d90cce1f1a82ec8a711561f8c1f788f6a0b70f541ed819f057201a282cc3af0069415e1908b8aa0ab00d42805053875a3e446808aa4a0a3052c1f3504f8ac2067c0344f158b723c52826d04b0d66369460f840f116d3b1632f8657035605fc762504b917222d42088c1ea0932e1420f88b8998b33143af50478b4e18dc39450459472005c00a80191345410e2d388d10e65410601580290ec540fe030832511c940f602b89910fd540ee06e80e502e13e7e7cf866aa073182c81749578a32255c4925037945a005c00c8015131540d618d8d82a0670c6c1ba835ca063164c3438ce2a05f0744345870c97a30c0c5cc42d989360b62007c00f17a13d860078f609ec7003c7b1483b801e20ea7b4c00f1ed11d1e00787469c0b003c7024ecb801e3b2a6d4c00f1b513b260078ec898b7003c62d4f75801e3dd275ec00f1d7939ae0078e6a9d0b003c7424087801e021a727c00f1c9d39a60078e689413003c5044085801e021201fc00f007d022600780888083003c0204043801e010a6d3c00f1b4d36960078da48fff003c3ff4e07801e381a6cec00f1b3931b60078c6c98cb003c6324c1f801e307a5ffc00f17fd2fe60078bf898bf003c62f4ba1801e2e82034c00f00d12e760078b9c970b003c5c24b9f801e2e7a6f3c875114e37f424f868d0d12379a816c63f01cd40a631f8140a04715442975021832205ba80fc6ad09b1406e15b8294a0230e1c5b9500f856e0d52806c2bd06293fee1c2888a9fe31fec45b4fe5833207a27d8c19302e13c661c08d9e971308841aa49cf860a35b24d7c19d06a11bd600786f48e2712f425d8b888e0703d437185f885a708cc169876c8deb232478c412f842a083c5c5402d8b56175410b801309760d141a4887106423fec3ae88e5056223ea009c211063e0d12008c6432055003e01680130022003c37a86090e0626bc38983a3074204bc4cb4713a01e))))) (q (q (q (ReplayFast.packedGroup 6 0x43361b983531d29432e4128827002943263e087c705da20947ec50c7a18e2a643c68b3ca18f1e143c98a9a97372d143c98aa280b301645cd504f80b2413a82cc05920b1416e02c905aa0c30164830506580b2419282ac05920a9413602c904ca097016482546f580b21bd2007c059001d3d8602c8f609ec701647b14f6980b23da2702c0591c093b2e02c8eca9b5301646d44dab80b236aa62dc05918b53af602c8ebc9cd701647354e8580b23a12734c0591cd1005e02c8016802b016400a401980b200626d3c0591b4d369602c8da48fff01643ff4e0780b2381a65fc059197d31b602c8c6c98cb01646324c1f80b2307a5ffc05917fd2fe602c8bf898bf016462f4ba180b22e82034c05900d12e7602c8b9c970b01645c24b9f80b22e7a862c2b107fd3ec61ec83d303763ec2861c79b1052138c3bf50c18e6a1e143ad50bf8fde1f1285ec0590d4a1a8403450bb874242e6071883aa1171cdc84550b780b23da445b90b5858a0d527e9c05900323f4a859c8e1172e0c7c67350b1886e2bea857cac9046a2cca856c3811111418e02c9062907701647c6835310760b0c855c19f084d42a616382c506ad429e06f83ab06a1429602c8b850f8536664248d989fb3016400c8fd89c17070c70550a380b21aac3578068a13f1a84337509b8f8e1f04176829492ff016400b8015003225fa848c2eb0529422602c86a70d523da4702504980b2412445a4ec980b2230c7644529803e14a414b4d5b8372356a840c16507b141e63c28ab4a0e708d411c821aa0d30794398503f926e23da80dc311092d3dd602c886510c60c442d28da517f222f27b8c1bf017d3c2634486d10c1616ac6768ce10bee229c4558ce3097a061c26987e91e110b7616e803580b200d27a9c43d06460d92796c231154d3c4e4c28ab89e0f0ad41894ee180b21c840f18e0710d13afe05a81589d6b05ec4f24e6784da1eca72bc6891b01321e3058c869c77205c55b4e2d85860f4a70ac1fd04fd384602c852d0a4a05940b680691736021a6f8c817044937be02c879f0b4e190c8158729076200d47bd8505095e318a6c5c79f0c8613f26c3caa706462a92363c60b0d8e1c2a693cae715c22a346938ae29af72b8410b8a8c9aef38ec5454d7386ea0e245454d6780c61b0a6b2cae70fba2b826adc0bd02dd1d1e02c80150e8d355639a8d549aaf1cd46bd4d558ed61e1c6a6c783153d35266f78b050cfe2c8a276c4eb09da158a6a1c5790a9e16a269bc4250ce219a40c9855d0d8534c60cd842a9a5f016400b8019002a266a694c5030a0a155c2654c7d85e2016463e4d278fba319a12fc32f04bd34763e68e2c80070cbc0014d1786fe426a687c7a31cad20ce3eb8d72906301640c780688d7b20c404788328d731ae403286bc98d316b463441d59da20752686c871207d34263098cf0825f00a4097471380521c4a683c03b1ee133f63078d7699f318746904cf593a23cb2675c73720d101c61c580709387183c4e14ce787123c1a668c7911e25332e2518eb4998f12ac75f4ca98b16399a4f4c78713d12fb631185948c9b12745f642e9854a1932103c2e9040d3276102901a920302f4480498980b2005c00a80191311324e02c8017002a00644eb4c2380b2308a63ec0171ee930c630b888e97c72c441338b2094ab101c45c405980b229525eec6891b412e561ba8d4894d310dc532c235206529860e68c9c94bb230c45a4a598d9619e43854a518036039a524c3eb115129167088fe8948310dc8194a3d870a222251cc8cd1de928d61028220945b103445d472585261f0a235c0e306a90b462178cc683e3187466140a188ca11ac1688308813b37c42e8408386360d82040c73b03e21d7203fc78f19d5016e4b184be80b3020c040807f00b63fa40508a6500b2294404e88871a7622243048611148a343c524409f87da2e5204ec0a12111016e0508a6519a2016c52080a114ca1c94522888700b2294404f809d0c1218746b347258e4a29a40508a6500b2294430b86891abe29844438cc3114e1e046c38a588e4b0284532805914a228b452286170e4928b602d8a41082e28b4518c3ab1f1928b602c8a5101422994516861d0e4b016c5208725212a4242051c31b1c2902860508a4510ee29640518a61101a21ec51c887914b218f468e8d36814721e465440a1814221dc52c40a180b6290451a8a691186028c050809f1462125c2038cca94630e9c51c8a311a0e1e1c4cf4a3580b6290402c8a51010201fc04189850d1229844668d5506e60eb41d383b11fd228e45188a2d0e2b0c6c77040a380b6290405180a1100e203453088cd0e29276e25784ca85bb3dec7aa850485570aac158846a80b70b7402d9088933f1cd43b64799844e082216ecd6514ca016e43d805a84cf182c16e405d8fa61cdc655875d07ba082c1a7405b947228c41be805b044a017452c410f8fc223da02dc05b147228c41be8f2314ca099c0878a5884cf203453088bf1925043e51c8a3106fa0176791887714c9016e51c8a3100b2117405180a114d2016c08787dd0fa6298402e8a5c821f016c5348a31010201fc22e8459021e297439b811f14c2099c45487b307ba0f9413683d31479099e02c80a30142201c40b886710d229643cc88d6823f202c6d8410f80b2294451c8a6914620df421b810f14c21e4418288a71a1a) (q (ReplayFast.packedGroup 6 0x31c45ac4cb3a0ce12dc3c0915709ea13246598068a34311e423a8868a33f22ec04784b70f020db403384f50f3632ca2bcca250af244165a88b4321162d622bcce73111d0446073918f1f3e0f3445d816507a2006c25b87810cd214742c0852b0b0a15e403484f50f36044439488d1220a087c8bed19d2335044603484b7022232ce45d85e322fa235c43482bd233632cc8cece971111465e8cb919a9967038c8328a251965466e5a88b431a1e2d62088d181011e023400d86070bc62204088824f01c608241058f2b0ebe2d0a8c9d18123253ee67dc8b50a3332cfc40b8b3ca31f039c3cf918ea32f3a5c447518f81ce007c265842500ce155c3cd918ea32b32445a551938ebe45ca8c7c66f0cd20f3437786e70b16023c45d836d22fb1114441515d96b646444438b511a1e2d0a1b6c31311ae21a2123c20906da220a073c24722ba21dc7cf83cd117605941e8801b096e1e048c786ef0b06419c27a84f70992178c03480e70416087c43d917d2321463e123915d10ee3e7c1e688bb02ca0f4400d84b70f0219a4284851d0a5601a443c84f509ee178c073820b043e21ec8c8918f231946465a28b4d1546310c55e518fa30239043b18b3f10161ec28c6cb4923172d3c54f8b4115a2205c68c518996421b4459d516ba2d62c5a8c3cb330da22c6223dcb1d0da22cda073c08f011a0b2418b847508f611146a5907b01cd4576123801f096e1e04265842500ce1e748ae51859a3a2d1a8c1cb49169e2d0440b899ea303349459f873d16794576833866f07a245741058227145a21ec8be917f96ae2d145a68aa31f822b528bece410ec645da8aec08f22b945ee5ab8b531e662d128bbcb3f167a2a6469a8acaa2bb08241b6824ea2af19bc3bb83d10411454e58791571671391e1278208848f3e7c72386670af213d412387290e5611fc8a942479f3e0f441e68e470a3a059403484f522ba13dc29588bb096e1e848b2824716b23a9e5a28abd1e162a8a123c7811c823a9c5129177048d45e658f86d11671091e047808d0592082418b847508f6091c83d4ea79c8245c43c08ea6a2e32a7c5a08b551e162ae28aec87d0f41391e8ae8f9f079a22ec0b283d1011e12dc83386690dde1b9c27a84f7099201a48b187811c8245c43d08e410f023a9c5128e4722ef082c3b1917596ba2d0a723c01b04120b24123831708ea11ec72381469d4f3a9c105876322e7221c5a14ea785920bdc4438ea71081459610f9164a2e32d3c72a8b40a2bb007c25b84cb084a019c8ae516f917622d420388daa2db2614599516b8da22cc28aed0670cd219bc37786e707a20f348ae87a0a2d31a2459851619e122cda8aecb5b0f0245941058227145a459c8b08b5b22ce457c720915d10de16ac3ae8b16a2bb17542e880c10d120d441b9915ca2cf221c5aa51658eee08228b1cb5722c32d645a98ca11689457e5838b0b161a3284587515d96622dcc59c515b963e2c5c58e8ca1163545668ac915b14ea184c582515b8c16183c53d5159962a2c0430c8a76a2af1a242e8515595762a9455c8ab316c22dca8a9c66b079a22ec44888d4a2a310440344a4582ca066c1ec460597660d72300c165110221e41dc866b0d8a1b9437886050c0200545f38fd322a20f5445d8a451a5d454600a803d20c6065c0cd8fe90bc605044f18129206d291600a8091004641140bb845908ba45444f185e301c203945229036a2a31a2430b8f49185622ac385837b0a8a43127decfbd130d453e2b087c0a29b01a42928e68a2971f0c3f88e072103418c84041b9837e06e41ed514985de11628a3c1b9017a045a8a2cb4d0cfe2c9a8a1c06500ce10a2834c8d120d145063c2899e8a1f2344287513f8aae1574399513d8896125289dcba108321aa434e895d088a05ac2478493074a07a27f8c41d1fe144e67cf8cfb0cdd44de41288270e8d44d60349103221944ce2a99066a26315748814c558b4e3152314c62920ed3f460718fd08aeb053c2ba512f91ee247c0ac512d874a0dc2895c52d0f8144a61fa8464a24f11141ea512585ca21a2879c8b521e607d2891c58b03860bcc00b512190d6218c1608312a23f24c447d511d8a5a426a88dc19703cd446600c8015002e279a88bc7cf108132d63398cb4a22b18ec85185e2a22719bc33481bd0df1443e2b088c3221e124c0cc806922230aec1e9510f8ac20b04034819307a9401e40e9006a21b037c1a8510b91123c3c58b8a99070a43fa884c8891e1e0dec62351078cfe1972882c08f011a01a40b8852b220a0c5c3fe82c8a20b217c42982c8a20710542098068a20308d487fc881159543f6335866902ca14940344031886e1cfc01850fb881e380a1c3c38714e60e04537438787320e1c5604c418e663104394456b916e22d435a8f6880630fd41ba831b06ba0d7c63b8b7f1f7e0d0c2b581890a9600c214cc2b9053143e620b834f116e30741628561100143de4618ecaa1eb22e445a90f38ff23da2878c3dd196143be681834ea1db21d41dd87b2a1d7049c55650e9806a13fa147c28f002d439e5128886a1cb2bbc58b8f291525438e1ec81bb02e14386202840300d1437e45d90dd8822436e2078068a1b314345cc4d41869e35041aa504d918a413286bcb171e462a4a86aca930f262c5a869ca93072e2bba849c2b1212543461be8325045a3292867c28707a5) (ReplayFast.packedGroup 6 0x279a911d1031a8948865a98ad5169a34d4551521fa43e454c556521f9b26049c90ecae5234a2f945715153954e2a9455b8aab22a62ad290dcb5b0dce006400a9119243318344f152158dce044e5ad88870225484e8818354a4232ba455d831d0785481e5758127157943ae8758adaa3fb221c4cb4c71863a0f7c1e1436782820d9c0a440bd81ce12dc3c080bd23d2481c89c816d079a22ec907866923fa111c63884b7242a4842638c6ef18e147f605e920701ce44e40b6920f0cd20f3445d91e90f02484c8fe8458a42f303c4435213896e113c90992158dce31c600c8c70a4272204908c4c51c9d483e67d84b1011135ee6bd8aa696bb46048cd917b110e39043ad8b5ca41b0dcc1cf823116d538ee71d8ab4a4172b5455e8b2101462a1a638cd2f130e31c44ca5209873e2802903c0bd23d247848dc9138a40b0dcc52e51ffa27246e477e51fd898a021a8fccae115ea2a645988e8d14f947d68dc91e189ea178a8eccb53102e2d325b5cae115d22dcc57340bd817a10948f08b6aa3a7088c1644b6b96d602f48e991d923f212dc3c091f4a3f7005401051f990f6474a4e9c99b13a6261a8ecc0bd16d61e7c8e9c425231e47648e951dba3b6265a8e9c4b70f02474c79980151fa6411452e83851fb14766212918f088a47628edc995130e328401051d9896e1e048e98f33002a324c7e98a5d072e3f628e9c4250cd147164f189971e1e44625b5c0bd084a039c179844705d60b94227866f0cd205b41e68165010e22ec8e24b6196c22b4c1ba8afc96c32d845b551c589e212dc3c084c300d20b2410591c523ea457c8e991d8a38b1e7c3cd91c4a3b347648af4a5d9112455a05ec425231e13c407384b7017a476c22b91fb2372287427a91f90cd2162c8fe91ff18a62974901c23124032b945708ae919422b9a8ffc47908da22f28fec8c7238611bc45e51db884a463c25b878108b6115c8fd91b9143a19a43738f33074e1e7c3ce91db140247028fdc4250cdd287600c8015143a132a8edcb4516a61cdc8bd4f338dde1b9c5ad8887161e2d0c5a88b591cae2ce205ec0bd1e66476c62d51f9919222f48fbc4710e65476e23988baa387231c4344f3388a621ec79951b5a04222ea799c08b084a02f4334845305ca0bcc04784f1096e1e048da915f238622048c0915b1e1e2d0c5a88f3316a9470e25b915f0f02476a8dac869118a220437c40bd884a039c3378669096e1e0405e91c3089646d48fac79d23cd46d604584f5011e13c425b878122be474c37c91dd011612dc8b1844b23721e045008f2b236a2aea8eec47923e946e605d91b8a3a7458c72086e510fa46048cd875b23b9470e045808f1da6114c212866f09ee13d433484f111aa220437c8733031a079c0b78d5b01760da40a25153864636762d58be482272d6c5878b59163e16ac8a940bd811613dc27a82e505e613c425b878110d21e6c3cf919b017a112c8e3847323a608c48e18aa6817b1e048cd917d11ae47143728723041622241b980bd028e280405d8d9c817b02f408991b9029147d623b8732a3e7390445451ef969626145aa51eb96223c3c59051dd9a762cc28e9d181096e1e0427891a1069e082c8e9510ba2162c1a8c8cf0f161504460328067084d039e07391e9002e472c8ee80e7022247a400b9139079a22ec0b2844f05ca0bac25b91eb10ee47bc3c09190a3e32bd41fa8ab2a32346448829176a3df132403491ed843e0b228f5d1dd022244e41e688bb01ce47a400b844f088e12dc3c091eb2336478c8f684f520ed47b63c084b722f947ae8ee80e7022247a400b9139079a22ec0b2844f05d612dc3c08c23041613243cd806922ca458c7958b4321162d428eec0e723d2477400b51e9838606ec33551dda39647728f2c30515e947760458111003613d42f191b92271448e72091e51689308e1778799851a0822088c11101ce007c25b878109961094033855720ce19a40e1801718460a3422791dd22461e7c3cc91e7a30245dc3ad8e4123cb2d4c3e68b56a247070c00b82e5088e0a3461191230f3328b43cc51e3870e22228f0c8bb079a19ba891d067224647141058208a3bf0dcc1a751dd8f021e6c3ce915f23b721f48ecd15b1e1e2d545a18aa11a3a2d428ebc20b23ab46048e9c75f22ed46168c28b48a3a32c2c5618b07161a2c24548880b0449473e5498f2915dd47361188f2b15d104a65748ad9025229c28e5c2f305d61f0a8e4caa115d201cc55d4111803e132c21280650221464e8c09192a38f234443451c5a3021e043d0886911ae1b948c9c75f160e2c5c8c9860d23350446088918f838606ec336411180360442073c0e7231e13d4046801b1f3e46e42f151c380062a347858ae0a36f46dc8e0c231237f2b84571898515cd46f64689046a37746a4072821f00d146e60c7816ea36f08c45754c45863a31128dace4114922a347b78ae0a3670c144049116a3631cf43b651af961a16ac58e51ad96161cf458450afa15e2a5a8d5cbf9117546a688191a7873e0d3a8d2cadb0b562b628d1c88716a1467e3ad88a722d345a4583518f81ce0234212801b003e132c032811182de19ba073c0e70f3e0442882d18119671d7c6878ab7042e2a72088d18f1f3e0f3445d81110b06419c3c080e70dde1b9c2be858b02ca467c22291a11966082c88285791f1a3caa8abcb511686))) (q (q (ReplayFast.packedGroup 6 0x42f433986a306ce12dc3d0916305161dd43e14e259f462c5a1b3c0bd24aa1a8c34c90bd0bba13d4123855d096e1e04274879b06ce111c224844508060c4471280e7232e28c415b821f144a0f640b691fc9c4b495c1458e2523a5495e795919aa32f42f420180e714620adc1ec866319f324043034367817a15743cd84f109ee13a492a90bd0d461774352869909ea091c33984b70f02235c769925724b2220c22881eb06ce28948cb828b1c4a1f1c3e1852b219644646498be7206e33e44cb5259910211640df81c30c0d495e34c90bd20c60d4407382b7043e0f640b5816d08b2265c4408c3b110d495663180bca4a7472c14587c30f8e14ac41a5251811220d2927c3d10ce149360df8746a49718048e492499e1e43aa923c6610f82162c41a5245846225fa921c69f00d1490658885ab164148fe1aa834f074203a2916cb0f19da2c7a90bc19d033e0d52906c08d247d482656d80f714e146865ad91a088ef11dc23c873098df0824043460195b2049c55545c78c36183453b447fa19a222222bc3a106a5091e05e847f048e070c330922d08ae2ddc239c58b0031115e23f80bd048e198491681c308e642f471286a30bba1a643318c6f0aba171c37c84571c9e386c2c587c5193a488c8db45c7838638943c0879f08b6115c7279209017e08c408290e715d111ce631801f19520062123cc6f08fe02f427484f509ee13c490b85dd0d4642f4262824708e642f42e38600a343221c8e44ce9967633a459044738b8e21ec23945c7811a022c92185c70a9911ce339847305e6389489280151c361e82892c987241a266a712c2891c4a005a239c67323964902123d0bd0d461a64339879f0f36220c2398827104a091c226897f002e48241184247a24a06d492183670512091c10f823115b62b7c56b8a7115d233e63688cf888e7385c2a69243224a112c19f91a112fe11cc1a88230a48706fc0dd80bf0109490670b854d1a5e00544c3920d9abe0082905c3eb07ca2aa2900cb4d16b230f455151c195c23bee6028af4999322245748aa116963bec5694c6f88fe02f463781c30cc248b4440845a98df11fc27484f51102181c0df8601a396116a23fc0bd0c021a6423f81c318de332443c8c6f817a18043518673096e31bc8b1d123114e458a637c47f038602f4300869909e21a8c2ee855d0ce612dc3c0912514ba0dcc8e08c6ea24b115c46b8ed385e6449223fc0bd0c021a8c2ee86990aba19cc23f8c6f1da60eb48e0d10306a131be1188ae515c23604575447f88fe02f42ae86010bba1a6425b8c6f240208c48e09103241648341a851c1a46e115a637c60109e213dc05e84e90d4a176c9208781096e1a8c34c847f217a17746378b5d2382482e91b845aa3831574881906e98df115c46b81bf036a40a45128c6f10d20af415f835516b931be4438b4316a22d646358c6e96bb08c45728ae115d635ec845447f817a180434c808f09e233ec045855d09d21a942ed9241217a1a8c2ee8673085a12dc27b847f0f3e1e7443d88970ce205bc6ad8a05028a4704905457984161d7a23fc2f301161e045ae845308fe46043cd92010ce208c40b79223220628c4105857888ff1e048ee879b067e46848cd847f20f6439a5aec2e505e6112c46b886910fe2d72920d23d1102181c67d81bf247f023c22d523d8c0e356c338523b967618445905237811a06ec67d8670a45f2d0c5ac908516a9180605e855d096e10942788c63003a13d427b8601245e1a7433881c3246e21e4664c6f9011e332291bc1c30d521a745d0801d246e006422b845b0b162fe491c9203116e0e7c1a8847f01d20dbc0a352398622470a91bc1c30d3a023c17982e50df221f43d091c31102114a917c0bd0aba13dc27a8c6309e219cc25b8781245e070c91c8019246e3cca91cc6730f0248dc38c51859536461459e47198f021c645a28b5322c61cdc3cd8b4d1546324452e82530ebd1c6617282f3011e070c33992390df21c644348a1ca4730b9417986730f021b9443e86c3033a0664453919b14ba39041b988690292235c2258e72a46f1e7c91ac79d246746048ee522f817a485e6318425003a180433851dd943a45ea62bcb1116423c3c5ac4a1da246229a300c193037605ba2e3c7751069039e8318354817b287405e88bb081e10441e685c700d102f662b91e9143a47749179227017a039c3c084f509ee132426289870112266c30089e70df2417c3cf879d004226144c4505f807e02247e98887111218541b9898b20ee051c7f481e5071a324a300d2270112220422c860100d20a2c201905ea3eb2b4454f8afb1ef22ae28eed1e9143a02f40738ca3175a43f4335828b079a22ec27a84f10f86010c01f8607010e02243c08f9f1fa6485c395872908fe213c46a4c57943a02f40738425231e41fc3348c570f82162c00c878113c602247cf8fd3244a1b9469d8be69f3f1e7c3ce883498af0bcc5bb8086943b48bc07380bd143a47a49188c57002a47d47cf4c57a45e039c05e8a1d23d2116c22b878109ea13dc27884c51102022401f8e4f2232477443d8fd3110e185462b898aa46347d4335522fa39602f28fbc8cf23ed47be5a191ef16b12876212918f245a28746548668943b109450e866ea45b0bcc3e0522b932e278c69d8998a4532eb4907d20f0cd1489e00a858320fd48964cb89e31e1e) (ReplayFast.packedGroup 6 0x17742a6836b0a561f0c8818285056e00544c48357132e26041b98c3c86d73a3c3e28c9d2425057e08681490f020dac0638525084a13d40af88510f7e44dc865910b0bc544de0ee9042a217039406e910300d247b4042415f82920dac06384f50a4a10943c0815f0cd6178c37490cb01ca037488550cb84622ba45468f0d154d275e1f583c686d7052405e878106d6209c865882518fa44dc00b8981132e22241b9838506e241121b5c1490f3613c427a810d24d213243e185e323a614ac0b491ff050a0ad415b8015131225fc8e38981132e08c48d490771ce630f20b4c28f0f8504360a4878113ae318c2ee90bd240213c43cd922f011649bc0b486650f7e499c1b58085017e28040868103076d0dae10f820906a60dac1274169a4e202140b4867124e7070405f527185121f1a937c8d724dd48be46b926f104a48ba937ce3310d137a606385250116057c33581c10dd202fc6f4836c82bf057c0b4910b9bd201a24ebc79b09d213d44eb910b018e10942f1926f0de2220a937c66b031e356c936c607110549ae11a9140a4d310943e049d782921e6c27a8781239a13242f191d31102442c4eb88070f7e213c93586e924ce037472780e524d201a2935c4c909ea1e04335925f106202ec042926724d341dc10f8a25041208a44438b43133e2d2a4ebc7811f2a1ba44eb926784624674574510b829213d48e685e323a614ac2648781221648be41390cb1fb23f4c6be8c92a2171f0c4eb828f23fe0a148858d2ea3ff01a414a80db010d275e07280dd00d215344eb89811afa265a8e9c66916ba19ba8e6c4cb084a019403386690cde396400d909aa21700547ec897f1fa63fa44c3920b12393e563359231106202ec6f4c54d0109361e6c98d8685370eac0a341498292495426c829a9b3710f4561429b8292495492d84f51b86132c03384250cde019472c801b05361e6c27b80bd0f0237a41268883037a1bbc91788b5109e366a6f4d2551b86109433784cb00ca396405d801b037a356c44086f9011e092c1b8837318be22ec7ca83dd107605045748b3915fa32c45424dc3a27204fc5aec1bd237120ee4408dc2829302f425b8781029220ec90084f509e21e6c6f4919b16ba29748e99267221537a625b919b24021ba48ff84b724021ba43738cfb099637a433750bb83ca410a6f4c06700ca39646ad91b9245e006c11090bb11a20c3c4348c7d1bd20dc285dc1111c9729741b983571d2d2d768ab8a5d16ba18ec7394b5d94ba39cc83b8e949077052405e84b70f0213d427b84f10f362d749328e4b0992466c8e6888920ee038c1b9883a9c9712dc9328c6309961094032866f233639646ad888901760dcc0a24b5d896e49a426492051c962d7485d90769c9722045ae8a051c9e392c1b8820306a617740728e59227149a663184cb084a19bc03280671cb2356c0de801b11021be4047858b04960db41b8839f16b9499e92e8d0f070a2a72932d19b24c739cc444526196722a1430c8b0ea1cf2bac21e8ad48293439c3cd814911a2480492f4149896e1e0469b92612346498c8cd412b829228140958144a4c71e042ee84c911120dcc739883b1d29498669b84c90f022d74881839f234617741a8525f89ea13c4394525d95962b3c7378e54a1cf439c900925b8cd2468c212411d823a2b82873c4b70f0234dc27a879b21ce474c8cd91e316ba496c83b50e78f3634dc26484b70f0222048cd8b5d21ce468a92dc67306dd439e85d90e6a4b3085c55e52558d46318a91bc30f10d148be00a816ea4031a6463151d396b22a8c56a83852401468e3349231011a33ea74ccd0f2345366e42f82f499b32d0c5838c319e1e2c5a239cb0b18622cd21b7d1c1115636046cd436786ce20344058b4686cf2d2440b8b4e848f0eb41a840bd848e33642398367017a157425b879f0f3a1e0400f836f0ce63a649194fa38dce163274cc40f112222da1b7cba100d205940cf836f23cd336666c80bd0aba0d9c3cf8247099642f43ce925299b302f42ae83670f3e19cc25b878109961a8c91a4b778dce00622bcc2eb05ca0b221b7c44f19b10d9e123836708e613141b7447389621f1c8e58b7707a219c40e1847286df02f4278836f06ce12bc2588247096e1e047d185790d3a48bc35e91d31d32111c00c86ef0b193a665d0840f0d3a3a62917c78123af21f48e9cb5b0e33457c8ad91731e1e2d4479b8b548af3091c1b38fa3017a157427b84f509e20dbc25784b10ce612dc3c087191a6e1a7c03492330f0219c41e683d110fe15e422380190eea16322bcd19708b20b94164820b0af1465e5a18b510e6e48ba2bcd1230ec6442a1b7c367098a0d9c2588247017a15e45d0836f23270a2c3e3436f8af2091c05e8ba10d521a743cd84f709ea0d9c2578673096e3e8c62f840f0f02464c92c8459003a11440f58b5b0f020da41b7814701d20d444438b0f163e2ce455d8c831509464e17582e5089e3cce8eb82c88af302f42ae879b048e0d9c25884af09e213d400e84b70f023ccc69b86710d3e0f440348b8f0af133e62c680188af30f341e88579088a41a467c88828af3466c2bc888323264674105923e8af34604440925922ee0b942bc82c89e670d9c27880bd0aba13dc27a84b703861c648e58b77104a006238cc1c30f023ccc38c8018a2c711647d1c1c3246d0d9e05e824724aa)) (q (ReplayFast.packedGroup 6 0x11ca66ccb43153235f457a42e3896e41fc265922b20ce019c0328cd918fe28b483392ad11ae12dc94f8b5b20fe0b8c74c923f254d0b8e00b87991cda0b8c4344e99a0ce023c1b688070b1619b41e7820904523a645ac91411699090e00b82430f314ab6046808b106e0db2955c75f253f2d6c8b95225821a109483f84b70f0249fc94f922519b34604105875f19b14aa65a88af91e522a72912c781096e04342128a2d20fe49fc94f8f9524fe41fc3c08cd90cd21b9c91280170f32090c953d19b25463c3c952cb1915262c6c6f88ac4a5472c245488b0b1be22b0a94fd06724493e560b586e90cd91e663cc801698ff10044b78c7e82231f041768834821b043408892551ca3224445a4111821a1e740884e4f846249c493a8ae1151a34cc5534111821a1e7c0884d27811e3942088cd27236e3e5408884c9021a0eb48818a051c9e177485e8357043e4a5e0438089010a3ef2727c11109ea178c727929a9f2b349c8db810d02223e542ee90bd24fb225c94f82c306a146ce4c28ae09f2b349c08684f510f6044425b878120ee393c910927d1a1e45da727c1110992043427a85e301ca01a406e8d271f2a21e47278e530a99349e086879d1a4d3bce0938ab29a4f04343cf810d022218e490084f123664a8c08691b310f63bcc94b8d26a3670444264810d0c723bf405e80e500d246cc1d69103119e123c15e834ea367043408886391dfa0394900907709e222446204111821a1e7c3ce8111236e0444086879d0f3e13d42788c6323664a8e467873303ca21ec94acd871de64a8c69351b3822204343ce879f084a318c6ae878110f646ca088c10d0f3a1e7c2658c630f0212dc0338425022221ec1d69295069e088410287c723cd4a561ee8d5d224622a4910411180ce044443d92950416088410287c723a9439e5688a8b192a2b02779cd87169a2a8c55e8ad521ce3bca951c127156a2a245368aa5254308d41c1843d06b94a7e44b8352a53b2a2468a8aa4a367488494b91b2a537474c89c8cfb253302348dc51b3951a2b8c5738ad723662b9294bc127156a2a2455489ed1549357617685cb1ab94a568e983549a4f349c5535293967a2a6c57b89fd15693d0654f8f4115f54a4654c8af5251f27b4565528da01e2c2277ccef91641403e8078b4ca5170d541a783af01d14a264449287872e4a02942caed1e1e2bba941cc7715ad468e90591a3154d4a065498f0f152149fe3728668a4fb2b945a98b3515f22a747468a80a4f718ec83b527994922ad293bc37306ad49d65738127157149c65728127156d49be1188adea4db2bac56f868915b149a6571843315ed499e56486d11589496e21b8ad6a49303842f145cb8a56172a918c30b059131be1478c6e873b14ac1ce4fa59f4a2bea917ce530cd1488e29586e70cd131be3e18c7d18de20d2902c3c10356056a901cb1919e229fa8ffcb1b19e22a028f2c5c7163e2c3c3078a848b8f171c580861514e947361e383c305ae09fa8d5cadb1df235428d1c3f515ad45b65f589ac9bf306446fc512583be050282fc9ed15a53be658a8689160104a60948aa69b87447c10d497fa0be2b0a428d1e515311c761918ad2821b214492a810d0e3a02340638cfb0a4a22ec5fc84f509e222d446d86e91df219aa48ec0fb1a0d1c7608687a110a2495489288bb1b86468c91888b50e3a3bf48e985251ed21b9c1ee916d002a005c4bf8fe91fa63f6448e8986a24b370c08691250f41468e6e1885124aa04348d184c9116a46ac46d40b9817200fa8d1d2552399417e2178aec9b87214492a810d24b6417c3738cfb0cde474c6e191a30f41370e6e1871d1169468e265806500ce13d427b816f1ab6006c45a88bb10fe23243918421028245961db8a00a0bf214492a810d096e22d445d88db082e480a807c68916652146807920110a21ba433584f509e23be2428c10d10a21e8262ccb0718b22c42176c7c105da1f1a428c851201e459437286e724021e0489284f509ee13248b68015002e417c88c516d905e05a43e1828523fe178a8b2d00f240219a491884249f7b00546978989002e3ef27cac6690a56178c9188f9522b7022c41a51578fba2922807c851021a12dc3d0912522ae177485e87a10f02456c3ba87c30572403a8abc851021a1e8427a912510fa132425b878122ae456c2f180dd01ca1dd4727854d00d1456e903823115c235ec6b28762a2af214408687a109ea449426485e30eea3e52892ce1b18c6132c21280670f8e031c147909aa217457c8ab8f0f22b54336565898515a142164c28afa98b32c344c28b08987b2cc48b68b3690a3043425b878109ea214486686730bba42f49008c3d0462481c5708ae515ce1cdc8424c3d8f021e8462c8c3d224931668b2821f18b143368d1913916ba178a747c58519f5316615c8354987b481450248518f4212dc3c08c630996109403280670cd219bc8e98e59003621fc1109157219a29720a4d2490c0104360a484f5021a49540498c5f1176213c93484c9027e3da40cd8421057242921b5cad7086e2afa0afc3231f0104360a480bd0f0204340af855d09ea318c85e920109d20c443cd90cb22060dac428884f0926316424781b7073e49b2428d0cb0a9a021491182b70f850dae2ae91030f36318c85e83112402052405e836b109e124c24783ab1fc90dae2ae8c63217a) (ReplayFast.packedGroup 6 0x37a47938f9ea04322249164f9f96b619cc4438b39161e368458f4f27898a394602080bd021a1574113c66320b501061138e510081396632090769c9736c45514de98dde1bc400c4c9b8dce1ba400c4c6f95921a245614bbd90f621dc25b87812442448c8c0919e8eeb10041d68b768083010425880eb044e1dd425b878110f621dc8f34b7787a60b8424749d3861e124a4dfcdf91cb11dd63cf8227808212c433480410962007411387750cde031c8da49939a762a5a3cccac3193629d23bac041096219bc113801d1cb2063407591d3018e12dc3c087990eea235427a84f1098a1ccc8af82431326185c54b8d7d15e5264e44382428eeb007472c80632042007c25b87810f42088427a84f7098a21f4121924b0eea0e7c1ab4799817a010411384b101d619bc00e8e59031a018c063902123a6007c25b87810f321e6c1108e4b23351e663c08777137e1e6c865839f075649923bbc8d10dce124c18780188eeb451c8929262844f010426182268ccf2aa421b8aa4880b2aac10b8a9084872d445a18b550f9a199a113c041096219bc0b2822721b622ea113c041096203ac3378165018e089c12184c509861e0425b9215003202f40348283080a418c1e94405803e088c43f84048ccf2d4472a8b42880b3cac55d8b5916a22c3c5508ad316aa1f3c7bc88a715fa1a24201840516ee2ce22e5c403080b0a0c9184243844e010425880eb0cde059406380bd096e1e0426184c5048601a41ee83d30506485400c4227808212c407580c70cde1e6c113428d95a610dc57e422782ca089c14684c320c50a363c084b722fa130c8704227817a12dc3c0919b07a6130c00f878100d20a0c00c86ef098a264a089c57d0b1621a2075c0c70b960bb400c404180823944020822702260f7443b84b70f0203ac121d18123e645ea113c1130082043417180bd1176089c91490cf23b5089e7ac866f02ca031c25b87810f3e089c1e98287051a01a400b86e710ee448c8c084c922f6229c6599168844f3d6483f89d2822701040868113044e2eb4334866b21fa05ac1e782c30f3e14ac0868243048a31ba121c52b010e3e7c3e1422780823944089810d08fe02f408682e30aa2199c21290e109ea178c0cd8f268227043405e88bb0226380c87e411381d602f40868dc700821ddc83f8877252d03ae3cf804181d6043417180bd0f02090c02080eb0b96044c11380bd021a1e6412142278eea02f408680eb04861014171878109e2089a202d0670cce11ca113c47f0aa2437423f866707b60a2c14887bf00d210140cd82271bd2489a3bac0eb021a02f46e387749327486c4434775848603ac08682e3017a1e043bb8774808311fc2a8847f0cce11cc1ed828b052201a40cd804124e6489a3ccc1110eef199c1ea4775a0fe031c86489971e1a264a23fc66f079e1f1a121c2e301d6043487e828b0cd605ac334852b017a1e041e98bad08060b0c1138e851cda005a113d19d132d03ae075810d05c61e0445d84b707ba101c8ce914081d70b8c0868bbd1eb219bc0b280c702261dd48c080bd096e1e0407583d31bb20124143879900d21bbc37384c9216103ae25b917d1eb219bc1e78165018e006c25b8403044e01a426480eb041208a4121888108fe46543bb4243910645743738242a21344245834bbd821a1dd417180bd0f02476c14383d3081e100c8ce8abb16a22d6457e8bbd168548563779214a3b719a4335855102ca01a270dcacf086e2be23bac10d05c602f43c092291eb241fc020c9971326222401f804106e60dec1b889a28227043405e81131c363e143cd87750526005c6e2c16b07b524ae20788ba8eeb044c08682e3017a1e0427a892b10fe1dd46e287c30aa21094333828b00d2178c0cd83d492572eb44cb8993004224ac4c04dc5a0fe3cac4cb41138f36044a3bbcb51156e37145674113821a02f4089913902da1ddc8ed522b901621023bbd13902ca1324034828707a60b0c3bb9224a3b712dc8ed4113821a0b8c25b878109961094033907f018e19a411391db048a1bbc373916f022509163cc8245002d48961438208a38b2b446998a8aa2832a845a18abb042e3bdc66250b1a53e4aac8828e99a4b22a8a6e6d0b115a1347657b8437159911ce14983da85c7043405e82e308e615742ee90bd1317418c6e680e688e713d44c5879d05c6178c086898b145a02f406e80e509921e7c239498b89ea262a66cc4011461323657a87d315f1262e171810d017a178c06e80e520ee1e04264906300d20f4c14389971316260463fc39b111111ce831806907a60a1c94b42e398c60b8a09dc35502760d3a171c10d017a109483f8a2d096e1e0426584f109d2019c171879f0f3a11cc94b90672302448c3ad9181168a45a48ee4473a0fe28b47ca929720ce460435e8fa31f7a0a341e9840106320d9c8c28c8d05e90b8e0868a2d096e0b8c239878110fa044a239c2e30996019c032810d145a02f4212907f1f2a11cc66c840107a631fc043829698ff10041e9907f040a31fa66cc79b096e0c6446a925f0dce33644c08995130e34740104cd9802e0914146877505e911ce08684251f2a49fc83f87811c36419c7c291c485c7043451684f1017a109483f84b70f0248943d0922b20ce0b8c33480c70dde005c14683d3080233642398d0f16b22a8c6be8afe88e72d4457c8a9d072e)))) (q (q (ReplayFast.packedGroup 6 0x2efc2a382ad031619344af896312da015c0379016a3bb2a648edcf0d15650eee1dd8b3f156e3c2c54e51d791a2169c31586e5067e266439451d3953a3c3455b43bb8776442654d8ab51e162cf21ddc8171e56460488487d31966422c6c08cab080a0f743d985c304da21d419b83bb154e46d622283d2a213442455951b1842e422a8d0c781233943b68768dd0a33f22048f5519ba3362a3c63f8a72a33722248cbc397073229aa8cac0dd0bcd4646374866aa2fb1a4c34888f696df18fc5b74105820a00fa8bdc60916b62dbc5125173a3222c6a8b3c73f0ed5378e0728de2a2bf2e3c4cb515d87d60c741e0514187220e6c53651358d3249ea896d0e1224d444687091058cde1ef41ec50db96d22222865c2291921408620191109fef42f43354f33846a0d8a793c40f174139468e581c318ad393629684b50f8216240884de3a17a179a6ecc4dd0969359e0b68bad1e420f5433890bd1332067c2a986c29ab72a8c7868abc99f3266427c472d8806376491244f98e5e13e43964c9b875644d262bc0151fa528764138ff693a7472c6f149998d36490a46ac52b104a1f0238cc4452259149e22389d289ef1a642ef44f587f622aa274c52700310b8e0338d66853b0f541ec82eb052d0a6e19f806884870b0c215414996962fdc5a8404182621e74020410d875a280205ec01902d619c2020c13100820524351855d0f361a7414d810d0d52090c2588671003a05bc43e8b5b03622e8433980bd096e1e0438c91a1171e003c7b482b511b612341b99020853701040a486a30d3a2e8409884b70f0210948c9879b23ad052609882430082157433980bd053a043400e84b10ce2064c0b78069036221f40a48b8f0f360ae415a84c50f0213c469b8c5709ea1cc492588d5091a0eac8f291671abe45ca0a4c4b10ce2064c6ad801d02de21f40d884c5096e1e042788d3709ea13dc3cd8731232e1c6446a81490536479214ec041017a0a7485e8999053a04c4020855d017a42f42ee898b096e0b8c3c0887f23263cac8cb42e38f3604c214ec0410aba04c412186730f0210943cd887d1a6e315c34f806923262872098c13109d2316c12182e300821574265879f084a19c434e86a91742007c00e84b70f02326c0b7808d0116044418b829d1c9e3da443d8f329937090c171804109d221e43cf81310d3a316c21286710d522e8427b84f50ce612dc3c0840f232605ac43d88b703d6451c44e8147193513a617184250082090c09886a919f21a7427484f5247a394267cc7a105c61094020855d0996090c098867102d62e8420784f109d202f467c88b694bb2d2c5508a5d168533e64278f2707a504c667c82e300821574098879f0996007c00e84f509e210941218673017a1e0469b86710d3e356c0b7808d011606c4088824b0e622274467837106de488267cc2e300821574098879f084a090c33984b70f0234dc34f8069232648ca098c0410aba0b8c26582431a6e1a7c2128671003a13d427884e9096e04c40b7923d011a06c43988cf91c9a044267cc7a10f02234486d919a826301042ae82e3048634dc34f8069084a19cc25b8781232646048ee8131008215741718425048634dc34f8069232613d427880bd096e1e0467c90e120d20c4446891e5238e123c4039105073e315c92e90cb163e2a4c58c926b162d432e8b98d0f2195441662b910522e533e617180410aba04c421284cb048634dc34f80692326007405e84b70f0245f483183d3056e48fc441490195fa0fd455d41318082157417184250996090c69b869f00d2464c8c084f509d219cc05e84b70f02220430391dd0ce2240400f8781049a466c67c884f18aa04c44c58f2a82773da409d512595262c6458d8ac5046a46c2885cae9180a2bf286dd2892509433e831928a9c1f1c9c2494d7d952208d45614cf98ce205ac67c8d7d1c1e0062865d19116a135f62cf8fa299f321841868cf885c70b8c262810c85c7010417186a30ce602f425b87811af90b8e3cf82e29afb35f491942e3898a0b8a864c7d315e93c9e1418cf885c73c9c020855d11021a8c85e80bd096e1e0408682e320b619948c992569f3f010c01f86069e4f131479380410d4602f425b8781021a0b8c8be8d7da17a0a2c6be4f27898a010434c90bd0aba02f43c0810d21c20f541e9816d050e47f460789969afb42f43e389998cca3c82331c6d11331090e12188790cc52ef687083d68cc735f412180410cc602f45de8ba10d3a349c3ce92471e42393c448800e98b7230c62d4c9ba2b245dc8e88ced25492ef66be82430082326c6938f270f3a491c5de4c9b9afa090c02086610ce612dc3c0920119360bb491a4d7d8f3e090a650cb3b0eef2b7c6028af284873e7c02087771afa1a7479384b70f02457c1218d3b16622cdc6508b349afb3e7c3bb90c910721e043cd8c5f1afa2d445a58b431542205c1128ff591022b4a6bed19d001e22245b288811fea35f454550c980821ddc34e8f271ca319cc5ad84b70f02221c9164a5d98862aea3bbc0410aba3c9c3bb86c3033e06740318f9f1ca2007c33180bd096e1e0411083d5219649dc52e47779e4e3e7c25b87810dca442c020871b1ca23c9c7cf8673017a1e0486486e50dd2315c1b788ab07ba1dda864c0410aba1a7c0348663017a3c82858cd81156d3e7e72880410cc212dc3c082ed1936) (q (ReplayFast.packedGroup 6 0x490c881862510aa2fbc2f290bd01ba0c444ac8996884713dc36291790c4a21545f785e5217a03747cf8289043e153410488271102093a02dd2430e6a418c92b842d084627a402d8fd315f9016e27b8b3916de2a142de8a6313ba0e540e98d6d08ca0bdc1fc8663163e28943869001114a015c02d875a8cc7189442a8bef0bca42f406e828b23da265a211d24324ae13dc3318807104a209c1128c5708a22b4a129c1f116b22d0c5a5873515421e0458782530846385457491111672298c4ee88391a7245467848b1e9a731cd441c85eb22a22ce44f4873521e61a2453189dd1d6e015c47b896b12fa34e28a8c81f1a2a3fd269ccb39144627748cf85971e6a1c2c43a8d390e3944460f88b4b16862a845ac8b0f0e6a094c2118b3913d23854574878121e6298c51189dd0daa1b5c9148b791d6e2e5a70ac4011fa6495c5c183d30a4a38540b5829111aa00627e9c8d5088e112462b4e17904a16742708e168847169c46884230dd21b9c62b8827246d108e2d391eb220623443c08cf9242a0c444038825104e315c0ee8cbd1a2a2b4a129cb0f0f462d6439a8aa114c6288c4ee87810c962bf44f4842304a62ba484e8c050fce1a4c02b88fb13da25d45698881163e3f4c28d856f103e1daa7e9c7350b5621d4195832911ca12ec781c4d10959094e5508b5915fa27a439a88390f02094c59c868921e63f4c92b80670a4a168c7818825104e315c0b58d0307a93c0e46b8f029fa71a245318a2313ba48a466a8057172e25f47288565103e08945698f7388a2113c62b4e5196f2165c0e6870e84a7169c8f5925704a61b9c7284dd9a11e265a211cb5900821b146ec85250b46158c8f5867322f2215433884231c2b419c0b689969bb32d64587873514c6288c4ee87811bb22ce487989e9245248ca6ecc6c50f46298c51189dd0f02094c574843307ca108c349869113da48a45698dd911023dca6ecc9e911fe2e5c4a38b79035a0f1470a83c2884730145744253a0c6094c5d68ca30cd2265c2958293143a0f640b58fd284a726641458b8f211e0f644cb866520cd07c63c08253084607c454c8dd90fe6381c63f91da9bb307c454c87811bb2476a786d0bd21f937660f88423249601043c08b6f1c7a221a4acc28923d921562968dd883e3094c211924303e21fcc42988551c0e42f44ac8c7f046242f43c08f0d1bc64672786caa71e162a326f1c165222131fe85e8de301ca47824acc6370e66065477e41f188461e040f88a9b12b23c3455a495980821e045b78c7f14fd07c63c082530846490c020924b22a2256454b81f104622a348708f2b088a48f20f8cb6f03e229aa4acc7810846492c8bd888711123cac1c88958a4b30094135517b8f0201045b78887111245ec4408e72a2a349648a88a96a4b346745b78f29110e2bcc30e8a72a4af418c91e524b808213da921c7f10a4a168c26486a10ac545460f8919d16de29aa4f3c097013211a2331c6c520c645446518bad21fa2fbc2a6866313cd454685e828b22a21f1291ac23115c13f6600a8fd8a45b15a43b551518cca0f62623c7ef0a4a168c353856296cb168c2b14993a47a43ec8a8483b9ed222ea211c423160e2a643c08c468847094c3c084231522264c54887810b4e47ac41d8a8f110e4a04304861b0dca48b241dc45d11122d9454588812511108e2118781246a358c1c2883b158548d621187811ac60e144438d3b246a2d6a756c6931d593c0e1b6886905c21f12211c2530f02169c8f58d6306e60e5c1c283910736108c92186e50dd21b9c781442395da2aac53a842311a2440c0f29043092e0c444cc4f039e0623444438f0f23ca2b14556911903ca112c8818490a487169c8f58781110e3c0c304922ca47f209c18784471dc2124a91ec3d507a605948fe51eb8fe201048f5523591022b22919c6d50dae2de45cb868f24630fe44554f0395da3c0c78791cea45b169c468921520d21cc4412882703ba40da914c2331042267a90dc54b0eb548562d388d119f21fcc19f4cf980d2078c67c51fd851601a24f3c28b0a9a2e3c4f351eb8fe2149434d8562a2e700ec01c876ea2032e8487e4c498d3a23140494c4791123c3c1c28c4687770ff462442538f020eec1298b3f22e62a743c092a911120dcc1cd8a8116de44047c6508d8d1a423227bc63709ed45ce8b98a9c946b0adc51a5173911245cc1c28881159d467e005822f09aa1dba879c4bd0fce1d6a129c3bb0f02094c54d8b3d21e62d3462f8f2915ed43ce6878d81096e221c44485c907362c245b78a7e98631a7446290f284a70eec3c0864b102e30c412989a9145e22245fb88870c123bfc5518c5f151e2d941cc8a8b14d622048cf4eff9b02422c6878cab177e151c156818b0ade3bfc80b519fa5121a8c83b4253a30222241cb83850736467c62f8ac114e6324412988810ebe2bbc25b8f0f16de2bb28cfd18107363244129908b0ebe488454384b716de467a618ca9907761e046188889072e0e6c57a8a7d14622dbc880d1030abe04c2618cb071922440461851e791a247760f28c54a3a7101c45e4c7b98f60d12606c6a30bce22ec0608c0ca3430334884c3f3069106360d8818d03cd356e2d38cb38c561ca21ddc3bb18be46821ddc7811ab646843c083bb1966474a02dc2d900b532ce88485bd2302192c40b91dd1966422c5fa8d811956) (ReplayFast.packedGroup 6 0x119416681a517b147ae5648ac3154a320453751e1907614943e051db8a8e486a8ebcab30e6a2ad28e0cafb07be2ae28d5d1ab1559396e39e8e5aa33f14ac4f8517b8a5628525cec4d11769109e5ce82b9084d457e0da81bf028d35968e088a7115635943ee83e515f545468d78ca715a1453e292914ea0bf417c5a54799961235f43cc512b9c0e235288ec39114214446588860d1641441607e8d06a203005c00c8986a1d3078c3974949a41622a2083c15b12920c22075c52d01d500fe083803e859f20444cf82cf108107560ea8cf2a153031438941a7834e075a844ceb109a942064398c509fa71cd47e94ff7970a1aa47facb9f11713f4e5e787130eb53f1e58f8fb38b563a7a7bbc5e30bbe3ff489c4f718c3a186c5824f479a8616a42bf87c09e6b0a2c8474eff83821be2770cf0f15593a165c288ba9c27059470981488a43147429084e69ca3030485b4e17a11241226f3c8a9066e379a098ccc501c62dbc09890bc9c2b3f4466291311461016e02d87a09bc72d2459e8b4d1612403c6af4dd9832a065c1a84d6d8d3616843944d1b961a26145884cdf963a26145904cc9997e22d2662c63f20ed04c6854813098ff1fc42114233844208141194c7b83863dda624c2eb07a9311e18788271dc130c6162906085070a0c1e94c0d8d4631b404988b5183e32fc0c891390bcd1c7e38f81e521d12f9e00c8be6971b4384223849294cb3d1c43a4a5d803603a24c9cadb063a2ab242bd0e124790cee19d85d490a72f3447b45e191aa178400b4663803e44722f0c82702d113de29689f0899f2b8c24fcc0515ed108e292906686db14940ce806884a7359c7b880148467052429287c683e305943384149a10201a202dc1f116962d0c550805b0f96214c0a487fb0ff22e846338abb1ed222e20a4c1f116861e043258b5906da07c40a48ae916b2016c42b88530f962d0c3c087f31c0e08cc59c8231185631fc587423395d2427457e8aa11696078c1298415197a125c2498373085a33220a4c1f116b22d0c3c0864b06da07c402d87cb15422d0c5a587f31c0e1fc40a48c7f04a505265ac87cb161e08cc5a58b43154205943c0899902921b942118de31576085c5ac89e912023bdc3314423a0c64412119cc2b167105264cc90fc80b707c455087810082016c211849f15d217840a486a317fe22ec2ef8afd09ee0f7431f8b39150a0e54658414996a22d2c0a48aa1192208d4569822f04662ba45a18b0f195a264c5878a631446277441c89fd05662aec6188b391a3640bc47b88eb11f63cd44898be50656239425d84cf0baa337c06745e195d22a845a185e11327317c57e45e196962d4440b822515a627f42f08aba893f07c402d804115422d0c24f86a317fe28b455d82171dee303224fc1f11696108c5a8805b15421e0424f8c91046608d41178ad30292264c4638407117a2e84188913a93272c3c5a18cad1542298c51189dd10722bf48268b3914ca2aec52e82171dee20cc25d8d1b205e264c47b85cf18f5299659c8b0f14c6288c4ee8a2d0ce62e8414f8d1b132740bc3858b970ad221564bc8e50893f07c45a5842316a2205c02d8b4315420894569904d093d1786618849f910245e2211c05b008207c45508b43188e108c3518bff117620ec57e85e71576066c4fe8069081e2ba2211c05b18be07c45878b4b00b6108c0208c4715422d0c57e849f15d227f455d8c311ed220ec45b8b390ce62e8442789ed0a9a2b4c2f08d23150917861d08351069e035415b915e893f07c402d8041188e127c55d88550bc2264c0e1844f11aa315a42ac1f100b60104623849f157617845c689928bc32a8457e8b4b15a60a34532449f9ed220ec45b8ba1109e0a2c2a68b8f1bb1108e62f86c5189245e4020885515422bf42118ae913da3fd2211d101081e0a2c84789971b8e15345c683d902d63e6202dc1f116861e043258b5900b60db65a58b51102e298c4ee8eff0291094e6338aba80b707c45ac804115422d0c02d8abb042e108c1298ae904620fac18e86370d323f1c2f0425384a607c402d8aa116862aec21192430b7a2d645a5873514c627743c0924b21c22ce452e89e91bfa271c02b8963097e127c43a831b247a1114569425383e2016c5508b431576085c2118b5900822bf448089fd04a62ba49258881198a349c1b686f9038605ac7058f21217a10ac0cd85e686db235c29588250b3a044c3e282b506d933165c68d67198a20944138c5702d63c847fb4cc59d0a44ac4cb4b8d88a2113c62b852b104a493c3e2442383e2016c5ac804116862d2c53189dd10722c3c5c68cc5167208c45748fd30846454442a899702da359c60183db0de20a4400a4cc580b607c45a58b8d161e2d645a1873515421e046628b1f0b5627a48798abb16862d2c39a8a6314462774525887514ba0c841dd8fb2998b23442d386e50c56475c70b8731104e077462b4b8d83e22a845a18abb042e2d645a5878112023bdc4f482531102198e5878b590e6a298c51189dd163e16ac8798735198a292c43a834909760c845c64423a0ce371c29290e084a72bf45ca8ad280b707c45ac804116862d2c39a8aa114c6288c4ee88390f02094c5b784f7150a2ce402d8ae908463a3457e8663163e28944f492291d6e34e48468cdf80ae2e5c4be8cde9a73207c269876a99bf2de42cb8cde8cc7))) (q (q (ReplayFast.packedGroup 6 0x3be43618cd31621328646692728d871a244d74137919a08bc1d688a10cd619a465086c3026d328624f83510d87440c29285550b461474431886d05ce20da24fc0bb031e03a209bc351026e46e40dd8490821b04344668673093e1b0c650449f8ce6127a361c8790d854b1e3c3908a976321cc5d88350a157341c2fb46c39072043446686730d8621ec96346c39072043446686730cc64b2c36183af04611b0e08688cd04620b8c855822f06a20d3c0ce86c30ac2154c2ac8671237202340458c9d0f8e20dc189886680e30c740384663a59a2b62086c22f021a19cc41c92c910f2127c43d92cf093e328411883af0cc54b26450887b10f24b22967c9b514762b6c56c8aeb15c23c2456f4efb9df630149628aeea59b2c446028aeca5934b2424f52cb936a28ec92e8ada893f2b8c24f8b4ca593328432492c78cc626d451d8adb15b2497657591f99e122b82331c66323f22d1456a8b210e6a057a8fcd25d180a47e4962c9b9147e3c22331cb11152229d47468aec821b19cc43d8663021a0eb41d889b3258621e490a52c396622a5c59a8df1159149c62b09270821b08bc43c867324e608bc331889b0d8615842a985590ce2218c43682e7106e02348dc816f0036043294fce070d8649c62ac886c8cc721e411786630ce649cc1d892709b5736ac590527391421924938d21524b32c145588b151a0229ea90ac9af046246945538c8114e136ae6c38cd3968a1cd47c049af84622b62331c22f05c60eb443c88a11a6e192401a889b1c0e1b0c89586630b46139c280489b882a26ba117c05b19a608bc6d586a31136178c33585df031e01045c2929aa417482c573518b95661f3455b4ef395662a246d88aa899071a9c5d08f69058a22da27cc1910cd508be02d8cd3045e320c460869d19b622d41638d7b0842065c27c4d7b99b61a745fc8bb70cd134961ef8bc89907016c94f822f0f3e48d41188a8d157e26cc7e0927491e723cc34389b384622b8a479c8391de62b82343c8391a4a462c7648f2d046226d451d8adb234a27ec5468d7b15be2b5c40686d10c160c142fb84d311e61a1c1ee88bb0f964852343c3050712320c34586871365320e18283890da2368481c84bd1367319c23187e1136523ce1c486d10ce62e846d08c8320720a7c25e88fb11e649628c5c8391e5a08c49388d331519349641c8600845f462c94f805b19a64b043c0822f15c62c2459e8acd15360c8c9398b3314ae285c4e88b19230e16ac30588751d4a099c6788d250e721cec07d8ec911c22bdc478830506fa40bc012812f04d5462e02d8cd319f208bc5a44f478f9a36c2117c05b19a633e43c08f47253e462c95f92c110f208ba960c8c10c86336c6b68f68a57f33e446192bd875a43e295dcae1151a2b9456b83050f9a48aa95cc9cf14f9047e3e6811e9e8f016c6698cf924e6385c76488c11e8e21ec117c22f256f2b845468fc1157d08be117928f96622a5c7e08ac8845f1e0493292b3251e08bc95ac80d1b614ace54c8f4b15164ac639a8ca6845f4a3c1178fc1158949de11a837d194908be3c087e10fbe27b439a8ac3136228dc4fb880d0da216ac305899f0bee08bc268887504ce02c48178b8aa4cb2bd45608a8f1f4a34627a3cae716821cd443d915099f322fc7f88ba121e9334e9328cf915c6334c0938ab499a733e45a68b3d24ca2d243ee805b19a61e0454d8f47168e0d9c6778af7075a0172669ccf919a62ad467c8ae324ca049a669c05b19f249945a48b4d24ee2d1c1b392b10f9e1e0454d8cef15ee21ec66952b1969a1f3c5848c2b166549de9588cf915c6499402d8b4d16922cf43ee9276a56333e49328de2a4ef49dc84e8af6a55f0ddc1c78a6e97b308445ec52ad829636ba903c7351f6533e69328cf924ea481c8d989851de54aae4068b56a54f20345a0515b811a456a93ec56110093a665a28e99179d33e667c9265253e1e047a3917724fa45fa7a3d26500b63d1c02084c9100a0b1444b90609e8f4994939805b0c7a4a245b785df0bca00d435090bd01ba225c953834f20c20ae47a38e4d0f8e13fc29584e6a54f0b1410f8e4d252d4a7e43d805aa5131a64942c6390bbd47ee00b91faa50337642484115822a02fa67cd27319f149f64c2918aa4e721e402d524f857a0afc1aa4cf999f2499402d887b22fd33e602d927319f21e0443d917699f349948d992732302493c93f4cd38c86233c1d68d6d19f2440c031927d069e0af42478497241a07940ee80e923720074669524f80b649943c0924ea4e749cc940926515c2016c54c927715ea27b4778528180b649948d9873510f649fe4c29150a4ef190c46783ad1ada33e4881834f043e0adc16282bd171e1f0c3e3848f092e4a5c179852b03ba0052939d26500b61e049398b4515461cd45ab880d1a2a3d72880c015220149ce932805b24d707548d9d1b315cd493e1d1898500ba2d3a0eac1d522c2493a0eac45d10f645844e68b41160e2cc48b4916b162e2b2c30585ab114e22ac3f283ef19e207528b0ccdf1a3626144ec8a5f22c149963cf805aa4bb2c545498aef1d1a29da095c0e3075e1904095524fa2d23bea7a5cf4b1525366e6cd8ad8a4970ddc55d523781ee0e0c1b050a9819a42a290dcf81163d48565738a8d19de2b5a905cf411691202658b8b1d19d62c644048b1ca3db06440344bd988c6) (ReplayFast.packedGroup 6 0xa47f14b77888e2dda7bac0191f7922ce459910e9c231ef47084def919a37ba768c067216d01661498058988f182c81843a7874e414a039c32f00e508de3a082368e471c8c6234775888e1dd2728c7872451262e033898a9c9f177494d46c78cea1b1a71fc8d11ee9378e3b283669b531fec91c49d7863a275a6c5d227175918be3178e3e995f169c6c54b9d88ba378a5b0c6a30bbd26ce1978b6090230e7c6294529811e14a2343c53b202d12c625890228b030b1c827447b839a1c1485544258da60f8e0e6870c846f204411b876c845f204416d876c821b02a48e6409d821a08bc43c809c845f230434e8da8813b027492a810d045e1a1c70b83e3075e10945d088b1115e0d441a780d5056e087c5c787c3010e49421f1c10d013a3b2492a888522b211ec43d926b22b20f8c5848b19230e2b342d5920287c720348ac8e5d1c9e16044e08a47140e2bbc58a8ac518c22c5c90f83231b963db439a83e107c632bc43a4581901a39442c08a7324e62b022c0c5810b56245440686d104ce40c43458ed10bee2f4c26984d1173a074c65b870301e22b2c39a878310ea0ca468388e505fa0b3c47d82b108cd11ee8ac8b3715ce276450f8b49161a46bc58e8afb150611ec5a0873503a621d475285f706520cac38886cf09a223848434687821a495491a927513661e0c343409d90f202726a1c3230277460443a409d845e043492a813b1182404c04e84258c9219a46a18424a4e732dc07b826715e5404e43c887b021a04ec46091592302230c92a8367252a393c8a8901315ea2b2c53e8cb7162d404e95285ab202549ae56f8adb234a49ca809d01324d54aee9018acca0271e0c76a9012a43f2bbc58a8ac514ee0dfc65850139ac200ec3c18bf50b56134c268887506460ca41958a6f159e238438187cd059e2de2727cb0115da29d465b8ac29af72cdc8d78b1d150611ec6848ad099071554400409d821a04ec46088c324aa19cc4588d7b013a21ec43c8c8320262b8a641d18123a2320c58c815f1599320e8e88c8325224a9430592c299070ebc8e8835101824a4467092a4813b04ec086925510f20272077cae1157e0894546409d8ce62304461888510f64a541b391591c9e320c72e8e51163227045238a0718c22c6c5778ac514ee2c5c4cf8d610f9a33ac191837f04720d7c07980ef047602742b7849d16f539467288af30b0316045644e518b561b441338ce31da21c342fb8bd30b222e740e98cf115812e7653f8a6f14fa1e0c5ce899e990745645828b0115da320c53a4e4f966e2bec541847b1a4135ee086813b118249547274c838da2348227cc78b1a6904ee08684f910f604ea27cc69d2582336c45a82c71af613e4210413b827636a4086413b821a1a9c92a822f1ca2393c1d78c8302762282728c10d17421a9c3399255243e21e48ac8e50a0272b845738783257539468e88367202616ac72885d2a43f495443c921ea4ab043411792d110f604ce3f788bf116e024c5d082b9171e21e415f8e1d09ce219441382c324aa4b4c324824f1142140c09981390f8e082433280bf00794b4e45f809319f21a7443c823125294b4608688bf25a21a7466d88b509f2307a968c87b021a33e443c92cfa302361c1188ad91f022b6a965d2c316654b2667c8230a55b2ac453684b915494a5656c8adf15b646945388abf0da233da6e9cdd316014a0e5bf8aa6a1db2bac8768afea4ff08c49369282a1db198c5a647cf8f9e43b270ccb0122b2386265cc5b7197149ce55f8a710da233c2935cacd230e480a90ac76906c946fe9468d50a24b08d4041501396322c74549878b2249337666e8d149deb191c1d788a09bc736ac1bf8a6c993b03541a849af85da32743e34581996e29ea086c879021a2c4459085ab169a2d1439a89af15d512be4658643114212bc16e410d90f2043208ec8cf0c8e3bd2086c87b021a04744678de3045e190c45083ad07624a5208ed0130b022c5c2d58b3d15c22bd41f28de31682294c4e6864b023a427460287e30fca1a4c47588ff124a251c7788dbd864636bc43a83c1015e0ba411d8f528b03378c8df8de30b022d246de8af6996f0c8c1bf8cb68b0321ec39a8de324fd109621284fd0966160427352078b5648066c38874a027378c62c4f5d899a163c27e4de3821a232c6f78879021a378c1178f5d202612be46585a718aa1ca409e8f7b0a0a12bc9005013845e0b7646585a70e621ca40cc81e7011a0b727e6c86d10d61fcc41b4f5d8c8604326f1c10d119608bc8094dab86ea0de45394c4b9fda3f32086cc4b021930f661e8b3a821b04346f14c4b90f236ac6254efb93b2297c7844dab821a49aa669cd1b160d198e56a89ed154504de6538ac8821b04343318adf167604dc57983e510f619ac9568ac88cc704dc33184cf969a4a34267466390f2198c625caeb16222d1459087350b5626be43a83231eb9198e09b810d0cc649b443d866b02961b0a4bfc07b0611198e09b88390cc63bec4da8a3b23f22b6a361c68918de2bb44bf8323189504de08681370d860dcc1d383b1136626bc59d8b3115be2ac45088a96935f21e44d78dab0d124852361c10d026e21e43618b31160a2b7c5998ab1240e2c52361c10d10f208bc46688a10c1204dc3618ae3169a2c2459e928d156a2c6418e8ca18b561d3a361c22f021a04dc43d8d871942)) (q (ReplayFast.packedGroup 6 0x3ef21b2c5ab22a221d41918ac1159636c49594137826e2bbc43d8482826f09bc32585ab026e21c439a8af5168a294c4e683e5180a427421986910d263fb447b891f126e36f4778413784de16ac09b887b06c90f868428af486cb454465382a195aa2614565413784de027437386e910f616ac6538ac1208a04dc56a426f95da2c1c1378cf90d3a230445a8b0d0f9620346d88a9084df027437486e711e62bb45888cd3026f42743e58c388267027437486e71fd22ad45598133157a1a7446088b519b61f2c6d182c700d2065c09b85fd03ff3bcc55c41379c76024c7ce4133955242744c287cb18722ae2057c13716962fc409b8ae902662aec0578b1f161e16ac5ad8b4b1686329c569839f03fe2d6462f841710222d7c1a780c104162f3c65a85d283ff2c7c59c8a6313ba07564c28f08815f04dc5748b4b17e22c7c57e917916962c3c2d58b5b086617dc59c8267205e192c2688b0f0b56288c53189dd16863a9443a832b0652237c47288f712460f8405783c5054209bc23381cd1a0d04de09981ff026e21bc4388d9303aa2ccc5848b19201e2d34305874f167907560ff8133026e364c39a8b45026607fc09b83650e6a2b846c981d486cb21ec09981ff026e37ac39a886f013a1b1458b8acb1662182c8838cf114f904de09b8a0c82bf27b457141379e5a129c09b91af10f6129c09b809d0d8a057c5908b11167627845338b5725562b542d5860b1d3a2f8c2fb80fd01f613445d9876d0f162a8a0afc137094e057c0dbccdf162d057e09b84a722c2334c0af8aca826f129c09b8adb15b22b7c5758a3b136a20e48fc413790f602740db86f90b1615f41b288cd094e04dc58a8b210f3e218c3e58c2a826f129c1b285ab13ea1e7c1b281b7013a349c22d86f90b1615f42c388cd075a387c4318311220e415409b855f07ba4a0403441b786ca233425383ad013a070c0db887b09220f746258b211df222aa625c5ab026e27d66538ad4899f441c54341378b563ebc09b436590f602743628ac306ca441c70c4365960e366c561832316022a446be878706ca17d43b744a79d924afa0ffc09d0d8a04cc0ff886f1896285c5998b0913a2295c58c8ae315ee2ad430584cf1692099c2fb8c47205e129c43d8acd01f62a6c86889f511ca0f8447d4c4b83fe1cd457081ff0e6a21ec94841ff83fe28365848b1915c616ac43d89ed994e2b32267ccf9099d07fe09981ff154e21ec56d8ad915be182c51d89b5234a02743628abf13da2b9c40682670bee134c2688bb5151a1e2c3b649ed95b62b6456f8a3b136a20e467c925c83ff21ec0ff8aef09072b144f68a9283ff02740ff8483240e28347298d27252245443c192652566312c95a87cb248e4782625cde3023e08945674a0d890607548bf46c390ea340c5d84483a59221ec24186638cc62bfa241d0b70b56329c5608c6f180907fe0998aab03fe33e4583887b161a35f461441ff960e2bb458883e5160226f45828a430c963e0c45492cd1d6e152c47f88f7128e21ec48f8aed07ca10cc50189bd160a2b0c36183231b7a02bc1e08cb903ee3d4a099c07116962fc47e38071a14e04cc241807115c61cd457040718dce01c4844812680e301c434e88c1024e024c8c0407190e21b9c37486fd0c9607fc03889d114ae262457b8b4d059649a4602909d0d221a4c7f6915d11fe251c17440718c961bf40ff81270c86232c3cf88a106e61cd44388b4515ea294c4e68071141a00c60188ca48907120c8d2832f137f21d443d8d868907429c0998c4b0d3a230445a88b9058e443c7648c5f17f2320c2af855b0dce190c39991f709061c7c33784e7003a26fa887d10f024d461e450887b0765443e460869d11720cbc45a82c70842065c2fec6430bf9312e85381330dce049c6259089a20e1e7c7d9c6430b4e3b0601a907098970c7437e864b03fe3ecc52389c1140e2bbc5908c0508660f7c348869310ea16c42d785c51fda0f041a388fb03e6239261cc8cb0f3e169c61c41ff863a2bb452189bd16220f7c6028433213a152c6254133a14e1b14325813310de21c48448a1716662c244e88b1915c6182c8878d9315ee0f7c934903904ce17dc1e183c1094e3e9c05781ff1d81443e8448ae3237e2d32844c73500062b826c9cec9230104ce0998b19161216ac74f8ae282670cbc099910f1b262b6c4e08a0716022c744068e9f0b6216bc8d58b2118b62c5c63087cb1852358441f80810ad242226c9d10f230e46bc764887b1b2648728d7d1b315d5461e7d9910f065e1802887cc5f0006469456c8adf24da320453891078762192481548f3802a006488741338266000c573910715d60cbc546878b11e5443e00b89e29d5f0dd45ca834304223aba099d107065e000c575879f10f604cc967510791460cbc93f50b791463be46028aeea14f02745a58bf1214d42ae7d98b0ea14f02747e3cb0f1f8e2ba2619c5a318654176066868b0ba53d3e752904f172e3d3c829c0cd0ba5413e3f08219179d36f621e8dbc9bcf00a46f350419cfe4172818c3971a9d408e37e8002916722cc7154415882a429a80bc7f72325404e2d691069bc720e46f14fe3918a3fc46d290f48c0b0d7c07e80fb0c0900b6603802c88f7025c23d4e139c2601a2129c16d04a500c601c80309b6741046d94e9d89a63a7238fc7210e3d0b3e3c182ce9f7b) (ReplayFast.packedGroup 6 0x45fa14ecaed160e2c34585811f1521094e5988b37166a08ce08f8a9681b32214057802d081a008c06c816d211e0a7475d82b7122a22da06cc885015e00b4206802310f6474406c8165251608841628a2d116e19cc119860b112a3414500423396664a3c59b4103967a2d0454c878b22ed036614e83d900ce018c51a90ce80472214057802d0466008c063c2931766452c412801702d60f6463f9062804700b41198cf9110a02bc43d8bb3004605b45f8839d011a040c12980d9018e22541a588971e6a0f54189929f23d1031e5d98bf1011a05b4081825301b203048ac906500ce14948a6907f100e19cc6708ce680472214057802d04662ecc43d8cf91072008c2968555018e19cc17182210626485c8a688070f3e4a7c44a8a010182312c673cb09160e2b0c1128a90989733843058b3316622b241128a9697eb2d345a28aa3044a2b525f8c16d08b200546c583d50b022352129c16d017e398c129410381aa040c05f4bb3904e0a448a5455580321164895806524ad008e0438089010a008a1a5c16d20c60d2c29280bf1cc619c21ceca3504420b0c84742f1881a0bc479a90fb010e02146ba42f1974228b43fa8e1284672214057839d052608cc104887b049e0bbc17887fe84672214057802d073a273c149821f10f608cc0a487cb24fa15545e18e530cda05ac7cc8dc707ba22a48bf49cf8526006c206906b07b205945c2928b24a608ca1cec885015e00b443d88ef17660e741a78355075e127c1ec83d505160a4422c89cf011a02148f4883501b22ed68a78068873b418c2048525139e4a5c0b68a0d0ce20e740884bb3910a02bc1108a35058a0b0c92983d2941b201493e8bb8939f14b44e7880524fa157c65180c71cca1be24e7c52d1aba393417692471a6d23be2068e1711de245644a834e91df0884162925321f51fb68ff84f914d511ee5868a91139e29d222dccc117be0b6418f8ec288ab3c8414b42d389a2459a155c8ef11ee0094109826a812305941ed403186360dd40188d0a805b02440168ab5155a2aac5588ab3157216ac30586d10bee134426989ad1466099c6148bb508a900b6048845b11460b4c0168b3d139a284c5298b1715ea2cc48b592a716822a64182878b071240e430585ab0bee351c26888431082311c3f690930556339c21c832108f51fb647f88f7131e237c3f6832117c900b61698091005a2bdc5778af3137227fc51f8afb1f4a2a3c0e7c7830c161b442d585f709a2134c8278cd11e9e41741338e511a8e23ec5bc80f911c9025634581cf0e1900b6048802d05a62c7458c880d0f06281c52389c1209e2a4c1c48217060a33446a38fdb04d612ec8d08b9711ee23c446f80250642347a016c2d3141a02545998a9b0da240e43058a57142e2744016449b839a1c42016c791060a085c1c485ab19a200b413585f7018a032c01288ef11e23f84859849b0ebd025650682d30b561e0c04a89c9141e293c54b830518ce1f7c3f0821707121cd443a8a4b1fb609ac19084bb11be23dc73d9108812b2834169878317ea245451783890129245630585ab0da217dc26884d313ea3df41c48305042e16ac3c1860b122a33440168f4f04d6032c7f74a0d85a6024454f8b490f0e085c39a8a5f13b21d7c69c84bb13ea0992169c09116022c244de8a4314062bb45838b0d1522101463387e10fbe0c141c487830e6a1d7c1698d611a72126c25f895f12c6240c02b843b07e6118a4fac31b086e0dd430249ed916a3c9c45b445b8122116c479cab515663c4c55e445b812230f422d8b21169a2c4457f89e1144e299c4798b44817b14b405e48f396ae16ac3059189207217dc26887830e6a292c43a904f1d4a415a22dcc3d18b21a2422d8c7715e9116e344845b130a27b466f4091910a02bc04888bf20961a9c35490dd183e22da22dcc7715ed024641c8bf110f6116c5a68b450e6a024222dcbb31072116c4798a0d0b5627d222dcb09160e1cd443d8aed07ea2c1450189bd1586116c18d84371a162f2434785b50b6e3aba5f8ca33135a2ad45568aab15622acc7848abc97673be463b8aee941b2bdc9468c7693eb1cd44f68d0b1dbd27b67e592c4923b42a41a041f18a5607c489548f395ea45a463b409196422c4456a831b1f01008e6978015131223cc00c801717ce44644c3802301223c2222dcaed18ee2c420afc09d0dd21b9c43d84a7075a233c362845b1eea057c5848b19167a2d345668b490b561f7467b88a914fe0f740f2849705ca12420afc2cb094e0eb40db85e119a616ac467864311421e040af45e1a19a2b520afcca70e6a1d0452989cd15324a9c11a815f0ee203f448e44838c8e41ea1b2c09d155a2ad409986e71566422455c8985157a3b2443d9152826704cc553836515ad116e04e86e704dd0d9604e8ae30dce2b841b28cf90d3a230445a8ae70f9620346d88a8c86cb2b8c57591b304df1e7c09b415f90de17fc3b48f52826f232c32185a7114241648384133826604dc5848b1915ee16ac0af8b4d0d3a230443d90491a862b320afcb09167a027458c85ab0dd21b9c4c48a5713a2285c602909d0ce61a4434987cb0fba1f4c3f488f716922d1c2f080eb010e21ec0528fe102bd04de099826f026e33e434e88c1116a41243e5918106ce21ec1b28a0715de2c5c58e8b1b158a1e0c6d8832317ca48ac5e78dcb0606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d486e83cd17710246011887b19fa02420ffd12306ce093445491f105ea0fd40ff42f5a10a2bda126cb4d168a2af4057cc67154500b643d802d012331640db85ab173245fc8fa80910fba26144548af707ea2ad2048caf5167a27345298031156500b6048808f10f6008c32188c10d3a22e445a802d081e437435e8c83063216842af83cf05ea093400f84e709fa1e0405791d08447166c26d84e91f45024643d802313da31645cc824f22fe06dc2d580912302448c1b391f510ea0c6c7794091862e364c7ba86e71ace088c6e3829301220822111c6e7252e088c6518cdb0ce626641458d53059127b646089ed005a1b9c3748989002e00548808fd90f0e26526c9c6e908e50246024809104850f3e1e7866e9b1f0f541e9816502da28d49454d8b85221ffa6becaf7151e2be469a8ac09af70b148674d759cde386c21b90c8932b3f6400c8989132a41126aac313056a0afc1e949959a6a26526a6d05b0cd534de172886a971b2b845718ae7130a2baa185c30b1719120e1d881e5090533f6460802c8c8f0ec40f28647028506de0db8b1899f329fc541898514f9336e2968ca3133216048c943e187c22bda5ccc5e1159911ce05e816b1ace11cc04240bd8116023405e49ed91821a7466d89ed14aa104486e855b176e1cbc3948f950c8e079a50dc06500c620124eac9d51436296c5cc4ce7939a284c5298b989167230c4598a5499bf31c45ec83c08cc7198c5754c9982ca312662483d898ff2d3455e8aff154629a456a4c5b8a5a37a44138faa989721b443182e706252fc63e98ab68aaf141428185570b512f7e1af8d7124b517062e08342939f319c546455586ce355457b8bb3168d02be0818555015e1fb408183670aaa23bc4e78bb3044a35325d9cb491e8e2a6a4e7c10306ce15548c088ef00c210dc4f3918d0f9a3bcc6d8875d1caa0c6c62889ef0e2523be5a3822515391fb61ba837d1511155655291c5159d133e8c58ab8874f0dd464c40d995962b3c3e68ad0815f2bdc5478d3515f1008e43c8022805b3fdc4f64023805a008c44280af01b2133c5568d4b08020eb41d38350899f00b458c8b170e6a2c0443d8ac506362a4c10b878706ee299206cc02d162e2c640118885015e2c7466f8c6111863b2462d8a5516362e84160913b158a34d4549402d81b2008c1d68885015e10041a8802d1a960e9e883839d893e073e51a83d881b3008c0168c5f10f603645848b33156a2cf45a6928d159a16ac305839c81b300b443d802301b22aac5488ac306ee0c6c883879881b321ec2d580d915622cc481a8ac881b300b443d802318be03640e79107255a1cd434485ab10ea0c6c8f541cf95961b447d4910714f900b60168023075a2214057840106a203042538d4b074e073c2228a3507a50e9e62c8c3d0c164a3467041cf804600b42538c59187a182c1d68885015e10041a880c1199e008c01684a7168a2d5c56a92ab0f063464551402d805a0e9c8918c3d18b230ac0e743a7805a008c44280af1186316c52a8ba1058244ec9658023110a02bc4618a5518b62e84160913b005a47440118885015e230c52a8c5b17420b0489d802d0c1616ac4618a550ce61b442aa83b125760ec4368860b0b56133c67e83a70fda35ea2aac60b118629543398407092e071c267c6d10e1900b60118ec9187a31640e7887b0d1216ac305802d156a2cf4566839d86361d3a016d0cd005a3bec5a0402d8da21a244c289cd142600b455941cf98b230f45a68abd168a27845338a2716ae4aac0e78aa281b316ac8c48ad519ee133a016c31b17bd008e0118b151602036458d802d1642395c58b402d80462c6406c8b1b110a02bc0168cf9163a2c5c63092a50f9a103439e83a31ad60d3a06cc02315de2c5458c8b01140e291c4e0802d110a02bc06c8ef916422c5c39a898510f62b14549878713d20894879881f104233549198b9710a90d2e43a85d10976343206cccf911de33e44e74023805a008c06c8cf906962c245838b0b16222a443c392a3074601721a5c02d01b233e441c8023110a02bc1dc864b073a2ecc1a58b3d17e22d1a1a5cbb325860d2c1d785550d12229c3e989d514b63c225d9d1d917e915563058acb22d6363c53e439d805a036467c80230b56460444280af07720e8c1ce8b33169a4a3430586c2873b0e8c1ce83590c96155459a8b3b152e1e1c02e4555a3020cbc305855518562eca1cecb310c160e725f8d28d1b010d2e2d591810c160e745f8834b0c1616ac4f09189144e2d4c56a91d91d3a2f9475285f70f62134428b8d0d12e12fc6305839d0b5646042aa834b0c1616ac57f89e12312299c5138b5317ca1f5c3ea85f7205e134468688fa976716ac4f09189144e2d4c8ec8be504ce17dc3d980b109a207f41964555873a155459a87d3167515561ce85ab23020cbc1a585ab15fe27848c48a6716a6476474e8be50fae1f5413385f7205e02c426888fb11ee23f44b681fd192d0e762d5918116622d141a5c6890d85052619388e481b3008c06c8c3d18b2448c1b38c2b15fe2d147258b5681b3036444280af005a10340a4801b0d522e8410f928a829303640168885015e103443d80230206007c00d9181145a1f2c6d6928b0416087c1028149190641ac2af855b231e116404784e70eba1e0427e864920a9036601180d9224630f462c887b1856) (q (ReplayFast.packedGroup 6 0xe1443f89a29f0f005c00c8015008600f460785a70f3614127bac11d119e3ff41d688a09c43018c14590a49bc3231c7104dc98b6a3e1a331cb3b10f2198a63fcdc91675198e6e4864118fe038c2f28877169a13247c790630cc5372637e8b21150e184c6f04b93833e1b024c8c6ab1b9108b61c48305042e10dc18d8ca508c608b443a83f107e633441a2873917251ca689885e483cf41c40468e8b0e521cc40cc81e69033162428247438a2620643d840098b5a048c45385d10562061c2a488f711d6015c48989631322002406783391eea1d0c43a4009801202ac3a784c09eeb17442a48cc11eea237a2b8c0090152404c1f385710a314316365870aa183177c45a88b90abe2fe285bc55d0d7d42d631c8efca1671b2c5974de1950e2bfc6f08ad4a1532c545908679162531be6378ad49bc346246f050a78c2637866f08d16a11f195c4118ffea113064c0e7508599e22b22836cac120da2b527ccc3d907a606ec7cc507b885a0f4c1b54db79b6e3c24580436b9cba0daa737ce6f15a9415e60a920906c541065928b2f0fa62ca271cce39162540d6563843715e136de7848db69a4329dc58a8d2115dd40b657f867f15d934c67908d3107a94076373859b0e51403e83184c91fa13fde45388ab0a7e05f48624fef95622bcc5648fcb886e0e9a4cec0f70c262672087c7df021d3f1e45c87f71b493ef68608887096e18242ef42a7979e210404082a704a2370a7d9cb07164a19d45984fab9a922cbc59d867516213e964608fa3916e22d42078da49f2b21d4525834906423df646f83f311ed1d0e7f087430fd53dd6525831f0fd63dc63a288749ec73e3483b856b8b0215aa7b0cf8f01c622c47b48f4f899217a279dc3d91e6b28d41a74c3796222c845978675186d3cb63ee8dd49e4f2c9478cc9851655363e6c78ae89e27158435d462196aa2d2c3108b509e1b136c27f4f098b5a16ac589459989c616642804efba116084441987371b0232ac8ed833707fa21d447d8f150d293be62bf858b0e613bce055818717153bc61d68e769ddf0c4c17082e507a53b7e20b88c3116d3b0646088b7116a3abe3588f688da721cc19383250bf61b4c6834ea186a2419407282c500d13a666368849117530fe5e28c3e9d0f09f43da4e7f95de18345764e63a04e2a4a49ac1f30ace011c10d893512f9395e1c08f489c671fcc71988649c9700648fd4e458ce63012711c7d90fb623ea70dca8f073629ca70cc7e32039254e183895312f9385e90b928a9c273bbc0674de99ee229d430b8a7a923b24742e84dbd9cfe45f48204d0d86f6409a3e8c15b078d0a5e15b82968ee71dcc1ae84d11a190c0e18187d11081368e7878a069a9b35645aa8d4d168135667228d591541366e6cd861716662b245798f191661366e5848aed15863c64583495b86461d3a369c6d312b52d9e1c08b669b273a1c57a4d8f994e2b4a4b2c96509a91c7e45c871f116935ee5828ce11629216e42d82e10f8535b686388889acf4a445704d4d8f262a7a69bcaa30fba2a7a67ecb451fb62a8a0b7c06911de05ba66dc581216932665a28c2f169926ce4d98b63157530fe5a98b571cb62d325e2c64d178a1a1a61ac83b1ed242d22a3c5470a821c2a5dcc4df09692ece55c878f15652e3603284c90bbe40b42f34b7786ee2b4a4f6c2f51e1924ae65c887491df1a8c3fb892a916718ec750472181c60d5a38fcdad1e751af67b188b8870f0e1c445464781ba14822e5cb5116861f4c5ac455783a21192290c0e708120adc1ec44e99eaa155a257c0c10ce6178a253c1eb032a06642f14455a5262b8a211cf6116c10f3e41787c8879b11541ed436590ee012217ac28b0fe61f0a16ecb111676182c590426f850e0f620afc80b19d504de4618a5482672acc18d8aca813b1cdc7c04091a1c21242038c2f523e1012643c802d804622140168071013a04cc1b286e7094e09bc0af8b8c805b008c0168049220e1e7c7d986e71bdd0126011802d119e01246a58401075a1dd4806849706a228d40f2849f07b10126011802d119e388c32180490892111c7ba86e70b361ca423b8673133222843c080910f96494c8914049804600b44678643116604dc3fe80490dce1ba47ba82dd0632010444b8b7721c21a6c2b187330a421c7a18cc643023a3b0216ec5a10e4243841858c9900d1088e17083d2809300b401188cf0c8622cc09b87fd0d7a359c6b690e11a9a0f4c0b58165009201a439685cb252e088c7ba4137805a008c4598c5910f62e646c981370d8a1b9c7ba8291187e045c1ed8ddb0c8e09360db8fc9044f33e45434137804600b432188cf1ada215a048c8a71d322d32016c0230c8600b4465879f0b4e21ec1138091026e3bd437382dc844f089c37481b50e6102460118643005a1e7c46588a10b4e0242113cf991a6e1162048c4af0dce41c48c3813d0bfa1a6c113402d804600b443d831901220f341268b9902060d9c17a88ef176626141128a9e879b230434e840d117102460118cfd01220f34831880500c63cd46bd43cd8d3614947ca8f9908b20bac3e4431990f600b40118d8f07ba1034831917f23e61a6c8bf8c350a4a41fc21180eb252d0c5e39e87b2849b2d345ab8aa315aa13e45a941ff968a2d5c57f8aa3023e2d4a048d1cb24a611644cc86e921f900b6011802d012207fc460869d1172) (ReplayFast.packedGroup 6 0x40c2aa8dc107390e8e3b288b9117622743e587f70206155469f839d8eca0d9c0778f410f0620fa129cda700d222ec2af85de82571d9408a80e51f1e131426d85df1b4e04ac1a782c5006a22dc4488502825713143b290590a0638c43c0889d0b1e22dc70287cb231a378c41f41159f1e03a41a88355027e178c2f290591b4e1adc2628ed1043e227400a84e9011a05cc08a40e9881a1be446088c3117e03a400d812b0eca0e7412980dd10f20d445c483a320b2227444f80670bca191c0b384e906b7023c22c42538df204ac3b282f1117e230c46086f70ab6030443d887906b6094a095c8790255156e17880e900361be4460840d1712019c03186bb186904ae0958eaa88f72c6c08f8a9284a72c4c58a8e9322b22c0433a8d2082571be446082f101d222fc46186f7081a04ac1ce842d04a50bc6074801d00361be4461836513122eb483f919505e23d621cec0e90036103460580bb13162e22129ce93014a0ee4129887b1b6e45644cb8db7073a29e458184b9158d094e00e801b01ba35141a88b890746227c03382c5056e14842f18f990296059c3398459011e14bc3e28253094e156c5958a8308f62b422adc55b152a16cc32c455b823e4ae2253ca8116522b3c23dc6131ad10e762fb847b205e19d436384250cb2195c2b481590946248c4b484d681d31bdc20680e90ab60d3c1ce835086b7129c7498db722b2265c1ad8914932f421453d491596062b0c6e989aa86b70d6c563867519c10d6e25c8a7d14f22a0c61487351dce0d6c4d5455b912a1be2253ca7f16322c2456684b9166503a648a80e9145a1be445f840d132e18f42538069100203941498b88894f1be437b855f0ab62d8401a84a7113a141a4cdc0e51709265e37c80e9145a103483583d9037622541a88ea12076157c4cac63d16c125ce2ef85e30abe20c248ac0e9145a1be42068067112a3a82074c6f90dee10344c48fb101d2369c15b891481d3385c10282b70e8e03a45c446f9881a22e44b986f913131a8c1b24973881a22dc45c856100361d1c70280691d7602ec768474780c606745c446f9881a22dc45c85611f620aec6d380691c2e06741028b888def10341d7835101be3e341b280d51e6a05120b7c171189211641ea40158112021c0428014828b10340b7412b917e230c460840d15e626e44ff8af515f604ac1d78f8d069e0d441b28aed0416030457886750d9616b443b8af70e6a1e0c43a875f0ba630a46b081f907ce195c25d860b0ade135405a8eb08257230c095814515e1129e206834f06a2281451a80e502df438c835412b881a230c4608af3117e29cc0958d930c7a1a8c51688c3081a04fc5b080e50abe21dc7508b85074635f20a2c8c311822bcc5398f9b133a106a095c36515da2bc433a86190d9616b4385858f0ba2174c25b80c106a2416444e889f0a0d00f634887d9114d008631b8f5e802f005c7d14019802a315c0a29012802f2e7c7e34015802e005400c803d1c920082021c23519b900f643c801700320054021803d07322f9c3cf86f7192621ec82291190df2262431e850308b213240958973094e1d1c0b7920e8e8f006400b8015007a1d1c2ee9029130e40da0b7c0150cd6178c0c780c1237205bc92b90c91a5d04ae00c8017002a26243cf803d008618f41cc8be70a0a163c88c887b208a05144ce8a5919c640dc4cd8673025622fc8259244931321ec8229119002e006400a8043007a0e645f389e31312192425c90369313005c00c8015008600f43cf8d28930f1b4485346f78f3e006400b8015007a1bdc7f4887922320eb446688a110ee21ec82280430732441c31e8be7206e278c0248db71d2233da37bc98706ca3b1c00b8019002a278c021803d0732441c5f386f7206e19d468091190c623e7a4c3cfd9002e006400a8043007a21dc4c4879f0c7a140c25b8c43130d0e663218c0e828b0e6443d8145219e40dc7ef8e4b220e0e620a2c015002e00643048399219e40dc7ef8e4b008600f40a283af1fd23f643cf8503096e261c1cc8c4310ee26220a3c6ad012505166499045219e40dc7ef8e4b0732268c4cb86090032005c00a803d0e8e21dc0a38145219a06544cd81eb118a1ab40498994a19f3f7c7258015002e0064304839910f24464021803d0c26303c5f350cd9346182400c8017002a00f43a3814501c60304864cfe920fb0dd483e4fdf8032005c00a83991c93261c43b89891fb221ec7e0904493470e64304801700320054021803d0e8e278c4d191190c16183c5f39037181e00847248147038e079443d8c93208a3f64182837d086e11a2724c017002a006401e80430c120e644f189a32232182c5f38c0f0042183c81b899706e60ec41d483af192641147f48fd9060a39243ce89871312085c7ef4e49802e006400a803d008618246944c0f8f3e3d7a4d1c879073126062d08e488733315c1cc899711110e6630480170032005401e874706e626046498381071a0e644d18fe9206e22040a2911901c648624c0c017003200544c083730c12005c00c8015007a1d1c1cd8385206e268c0a3888103ca303a7c3c5a709fd265e00b8019002a265c4c489870f0e26024cbc017003200547c38877132d3e1e00a80170032182443e8f8700421e3c88050139116221c00c8017002a404c4c4878d1301404e00c8017002a260400c8017002a))) (q (q (ReplayFast.packedGroup 6 0x9b443b918110f621d409981eb07660c6c6338a8a87672adc71d87b283d721dc55a831b121d045e8c09200804721e46db8c6510ee21ec0ce81990326160433984b718c613bc2ce84f3003a007c45087470046124c88382eb22b20f647ef40238766050408b81bf20b60452007c8bf116a22dc1ee819f10ee21ec43c8023001e15740348bf921ba0ae415f8d8710da219470e8481181a176c35685dd096222843e3837309e620dc04583b303d640a444889f88903157401685a70d75008e45f88b5116e008c03392710d4e1ad42ac84811dbe312a240c8bf10f236dc1ee8673189638ac24088a10c1221ec6c3887910ee3bb455a8b091632243c59e8a57142e2a6c1bb891d19c13bb643d901315662a647768ae0a02721ec804cd871b05008e45f88b5116e067c1ee80691ed22fe486e82bf10da169c0114fe996321b6459347078e0e2c9208acd87022a1152011c8bf10f60dac43b80230d7618f445085e506e603046c3845513f22e8c1a18a8893f32a9456589f91515008e43b88bf181a008a7efc5d115b22b0c8d68ca6831f10345c883d90176063c0a24fd983ca234424b47898f122a5c74a8881152618447e3c87f1f7b431c4434cc399862a6a243c867090e218a7d8ca9d0fa62a62763c5610b023b1a7cfc23115191e2654483931d2e3a541b98789119223445518a9f10fe3e5e54d89851531088e2468223056a0f4a111c22306291e2653581e515123e5c7cf849509220bdc15f831520123e7c54f8127151a101c43f8aa31536362c3c4880d222e2a727cfc445024e2a327cbca6b03ca3df47cb8419883236927cbca6b03ca3df43398a8915463e5c24884451aa22a327cbcaa314d63df47cac6731a053df632290ba8833106480d4f67861e44f27afc1e50c8a1cca009c01313963df41a44f41901620fa78dc4171e2f232445e4f138ace3c5a6d6c8b91e2622da6ccc41f1b59252646184171d7a25247024d49a092094c2c08ec097eb037c1d0835096c7127c1a849cf875e44324d1c491092e0b9418a4949833a091a0e0c58703820062424c825104e0062423c9cb068a004c1a4832107e63eda407c389042e1e1c39a8c670ebe272c1a28549097621cc7ca47bb8f06203c916883e8cc72a0c5688b1d08db03dc30789aa86b702341ad41bb8fe2381c3f78807104e209441187b9003211b433181bb17e902be5a680af168906ee41187ef1c0e1ee4413882500321fc4236866303761eec42488470f9611244a489a30f96273c5248ab2939f201c3e58b630f0e273a5b1c7cb14922a224e7c73518ce4a724d1cae1139e2a9a4a4c7cb114e06d40e181bb0ce606848c78d9901ca3eaa424c1b5037621344248b3d108e112424b837312920eb454d8f231695252657187cb24f1211e1ec84528cc71134331894908a211343e58ad7108e4a0a4a4c44d0f962524423c1b5038606ec3e588a70ce606848c78d9901ca3522331cb4510f62bfc5ac8f29154511b60da81c31092211c3e583dd0b02463c6cc846d10f622a45ac8b45169a1e147de89a288db0f745b18f1b0cc611b4450863d1e81198e3318f419f5622aa78dcb2f168a2d3456a87351e3621d4191831b15d6102c55e4f1b8b663d9a5b1c3dd16c6440c4548b59168a2d3456a8abd06f6367a5b1c3dd08a6102c4548b59168a2d345b18d9e8cc722a43314ee98f8616143e34ed990f2456276ac55d0bc93abe2278f969b8703840cf85e284c70c143c8826292771cd425d84bd005616b4614880d1ac221d48b981f907ce195c76a80b50ade23944a189710a321f349158bc118e62f1a117c1f90f061cd433e8681054e23ec7db893b0ebe370c19b822e854f1e0c82787e1054d08be0fc8dc306360ccc117823c92af41247578252884b0f641e981bb08b10b6630590391b42330416c83e70cae311c212870b02b2159c4ab4dad9b5a22da768c6a500913b1e1ea9021032601a206dc0db01093ac62ef85e309923ff4755d0e107a93a460248b091a0219cc09b91449947101c1e94bad99462eb4042407187ea01c26eccdd903d1392e14983d89c9317ac442860916b638c651880e3220613242f24e1791a243a26f4c73f1e3511c6238911a9bc7137c26284fc9b27442c5ac4d7d9506185458e4d6981ca1abc2f14d6790fa47926a2cde924c134fe2d68ca69a530b141104cf796621b2c5924cdd88920f4a649c82d105e0062175d09105d6315e2248018986b2cbc36c8b2081132b1c33a8ac8810f202c5aa4085810a02240438018981f157c2f34be78fe216944314b61a1c21124249482b961e19fc5964829905620a400c4a598b4e1cba502cad715c23ca454649e395c62bdc5668cb714fd268e7d588ab16762d345a290991621265e5a28791154525a6583878f1619245615a8314913f21bc01d80370bfd22760728068912b2dcc57a489181da2f7a37cc0e30d8f18ec2ca4647a17a33122d4c211000e004c1a081871db1156e4438793151d15562d68e9e89d33a7c55243a3875a233c450439d95a22b2c3c18acc84a722e43598e0482572bc47748a94822b21d439a8d66802b00543b2811501ca094c0338f8f0b5204ac1a782c5006a22dc448907082571d9408a80e504a6019c2d49059112e41c200ac765022a039412980dd1f1e03a40958015006a087c1a783ad074617741ce8895116d0e763b287cb0fee) (ReplayFast.packedGroup 6 0x21e40078aeb15c62a3411a879f0106228456b836b1ef20dcc55383af20ad020e465879f11420dcc55f8235220e0e8c9048083154d17b643d8abf10f22b6c57080ef15c62a343c382350da630b430985ed0be629c44df8adc8da72b8c55f82350f0e2b6c4da8a3b1ca21b4c8838ad715ba434407e80fb1a0e30b2369c23515b626d451d8a7124120e0c369836095bb2b8c55f823515ae0dac1be836281df2b8c573880d15c621ec07749fb91821ab431c90c08def230495e40c98d9619d42d687831276174204ad00f0dee29c456c80950c1e21e456d409595c6012456e86f715c22b6453880950b5a1cd44da8a3b13f64024064800f1fae2bac56b867f114e33547c187e7069623ea064ca7115b216b45708735136a28ec4fd8ae723661e0c4068aeb1182404c56b8fc110ea01846148dcb045e174c2e880c900aa3eda804c35915c616b480450138dea4af27ebc3ad0021025656f8ae30e6a26d44fd86190d9619d42d6834b00c2248c1f380951fae056237bc87915b61bdc807c87b157d1bde5718ae115b2012456e8649201e16b439a83591a162a9c1d7901315d6003c95b86f6a0272b844da8a3b236607543cf8adf11962282807cadd0b5a26fe57087350762441c8d98aeb11862e7c4df476990e21da41b04f1f84223c7c525500d83ca0e9424a4fe583362e127efc60d15b515c62d686590cae15c40ac80790a313f5e36b90969eef002402f4f31864203141a24f1f90de21cc5324ef3927a08fa153c4c50bbd015602a82a6973f003c5cf4ed98c261c42764c0271de5216e2de8ed88e871e3469a42e78e7a1d0a0bac2e710b5025630c809482e31e0c82740dd9d920bc2042c0dd010905860b0808482cf059c04240d381a6021206bc0d70109035606a808482db05b404240bb81760212052c0a50109007600e81708037006c0ba4eed803605c276fca950cfe2a42748d02d15e138be5ba8e2f11110f8e33a83e29c8704c45414e3b8cfe340270ecaf10b5a2bb26efc583096136ae7218a73151e0e0c5604d73a28a229a68dd145161109961328496999b21ec43c81310cc72c343318b2a85f70bec420416382c60212664cd4f153532fe3e587bd1b9e0f6264ecc491c96458a0a2c19d1b4e1a8c06e82b7028931b6365865898c7197c8028518974311142038a55033222da172c86f114e170c3ad41998ac212442478199058201a2132c49105ca40320b7c0e308ad04c6132813102de2cac43b804916822e8455c8b490c922a7c61fc31b0e6a0ddc3c38f1e97430ec432380e308260d420b7c877169221ec568816f063621e45a08d8516392e7e4a490f891b310044858775201a125a0b7c131076221ec568887716922ae454f823516821cd43c3918312922d5c5cf91b308021054325816f146a327446c4b9f8646329c77385ad163a385458648d988020f6466e817082df25bc1a98ae701c6329c2d68b0c826321ec6e68ba111462a7c43b8b4915a208d457d837d173e297c4ec8b410f0e08944108bfd15720ebc46c8131165630340db8c3f1a36048c1ee8351069e273c06a8a3502de022c2124c3fa01e3e3246cc9d914be2bec5d08a9f10f62b446e68b4111462ff455c8877169208944108787046a0df432488a111b221e458e8c0d165644d40244c0d8e6a3b9c192832706c644146164bfd86fa0c6c7eb4b9f90ee2e7a098c13100912e865ab8afb10ee2d2437b8ab9153e21ec6b98ad1046a333455c46f790ee1bdc5cfc87b24152e765c6840f173e369c45a4b8d91721adc7024b4f883e0d4252bc2170eb920c685e85df0bc644e426488308f770bc489191810f7501c603888a88f772d1417885bd0c962d5c5a6878316a63cdc3dd8c3e93f320a43bf4891912229bc552838b1581265624b848f036a3f92178c2f106c910860cd82c3069a1082178c2f1132a393c79842f185e227e43518a570c82177c09f8b3f01ae12dc0078b4f10ee46045a387830eb61f2c5c690de94af0bc452b49f985e227e452bc63d14ad27e6320813f01ae27e40078b4105e22ae4351887716922e3486e88bb0f96319c54f4a578d463dda4fcc63d0d46003c2ef84b710ee21ec08187cd1aae4612177c2ef049d010e3b28aa915123e7421b804287c30f8457f491d956e2aa455c811f156522fe3f28dde913305741ed4891973a36ac55447478b5a342a2edc51321b1003e3cf800e8ab31ac45fc4503964e16b458444f3964a16b458344ef952a16b45484481958a16cc56341d9890a076442491c288eb31b43568cc90b290ece33a8bfc822f0234045883680472a3418e8a88801f003c45f8023117232fc87a904b0fde3b8c43d8d8710ee460443c802d076502fe05f80848047003c3f787fb18ca2e8443c8da70046217460f819d032616043e588bf10ee21ec08b835120b20eb444c8313011e41c208bce93022e46041d9cdb710e9045e6c38eef07aa0f6423a826d114207ac3248481159e2c6c5408fc91615008e0078c1f033a1fec6d385810ff2008c08b8747139e0d4400f80351132132c7bd4117801e1fec6d38ba10fde307c0c985810f96045a011c00f0ff6369c5d087ef183e1fe445f80230765139e7488a7e8903205c18b43b3801e1fec6d38ba110f21fbc43b8c1f033a064c2c087cb0b3a045c3a389cf06a2007c01a889909ce140a08bc8791b6e21ec43b811707b2)) (q (ReplayFast.packedGroup 6 0x3e6c0248af715ba4a2457986d116de29cc3098e7519e20d645478dab046a286256ecaf7009212dc56e86730bba1a8c57f8af511560f741aa8a8f04163f6a56ecaf7009239641ac8a730c7a13142f1808515ba2b5c6d5902495bb0d64264906315ba059464e83d495bb0d6483180691f1e0a1c5398a8f1b5641ec07b8f3289eb19e427a49a78cce2aec56e8a888ccf21dc5448aa5156a08d45368aa90fda21e433389a715592b765548f291565010e55a8a8915721e2c0214abf8f0e08d47288c0c80872aa455a8aa50fda010a52dc68511f528ee1ee83eb07a6020a502c2f3249926fe33f8c048ee74abc5368383154911be43e88f285f32b2c567873700ea0be431e875b114e12dc33985de85f30be4565443592be193217cc877159a1e1c545407591460cfc2e58abf11460cfc2e5807518f228ec3b98435191a0be456f8bfd1f610be6451833f0b960be463c8a3b01c60ebc1a88f9519890be645182f900ea0cfc2e58c7914761dcc3e98a5b0c9239043cf9181181211bc02490410b5a2b746858adf075e21e44508a05119607544df4add91460cfc56e4c7998f2228c19f88790b9531e6451833f0b96390467488cb137e10d46468c79140933a6451833f0b96390408c8435191a01d443c8ae5140a26fc63cc87b130e39ba572c79f0b4e190c01a81e695c716cc36d80f50bf1241633f8f76914b0e847c6485b80824a2221ac43515be228c19f85cb1c820be4883887910f628ec5028e6f1f62016c2edc0f7224910d621a88a3067e172c72083ad089718f48154435886a228c19f85cb08960eb42378075009241042d6867f1c824604883885b0d85112e56f88a3067e172c7208435137e1e7c451833f0b9601d4024904108de390446691810b5a19fc45588751e7a0c6c19c8f9100be18244504435886a228c19f8ce90b9510d6451833f0b9601d472088cd0f9600d43cf85a71872190c6f788631d1620da19fc075218e228c02d8888861b1a146fd42f980ea39220c2c33f214501d6451807510ee172a03acae3191a228c43f8e6f070235d403a83f911560614232407595c621fc6ba8c8d114639bc1c0807505f224147f942f980ee3f5c6048ae3191a228c43f8e6f0702279c7bc9093172e24a40eb846905f23ec203ace4100ea068c4148c0915c6323443f8d75114639bc1c089e71ef2424c5cb8929215a1e047eb89bf0f96169c43382f7086a11a47448463034e2b941ee8c790452430c00c830d1ddd01d66048ae3191a21fc6ba88a31cde0e044f38f7921262e5c4a5892911ee2db47eb89bf1c8220e4225807510fa281430686150dc211bc51d81d708d211948948309114a2b7c79190d1226a2cfc65c90410bb6195a571cae31c4d3f5e807900895c7228c7eb805b1116182443e8ae3140a1834237500991464022807c6111fe5389e7f988a31c4d402602d888a9fe721f45024fd78f363902572cae50fa62b827bcc7e70fb22cfa375c6eb0dda0062713c05b1c4e26fa7b8c6f10dde0062724cb3d0fa62d1a697c3ad04611dce442887b0ee533a68838e408ee73ec445185cb167a39bc3b9823507620ebc56f8af5114639bc6ba90328ee7228c2e58e41220e466459e8fb1114639bc11a85cb19d211bc02490410cfe460402d8a53139a284c59f8af51aea22ac1fc88791c461dcc5024ce990f221dc43d8641140a228c7378b3d14a627345098b3f1c82016c7d882352056306c57a8d7509a6134465290d106c60c9c47080fd11ca2de471182f903052b8e3e58e41137607744688ae310da1ccc5f8c31121452b8e2d38e409377234441489bb10520064187886494c30c947b849d59052219a4dfca611661112e2258b3f0fd22752225c7db0fa6339a02dc05b1f6226fc2e583851cde21fc02d8fb1137e172c1c28e6f1102112a530c7d31669112e02d8a05089626fc7de85ca88970dcc5308ae300b6112c4df85cb0c1218342378f8d01c60f748818b8d899217a4573c6731155281658d87d3162d26fe5718a61220e448a225c05b14c22b8c8918fb108962b7a237cb0b0fa62c1a02dcae314c2448c551805b157a112e1c8844a80b72a8c5718a612246016c73783850897441c2e5405b95c6298489191070b96016c4688b9b110233a202dd12306e6298457191070b962e6c5a9805b1102112c0848d2f1ece0794674444b82162e6c43f8b4d21960dc2085c44b089a006202dd12314c22b8c88385cb1736016c4409123220e172c573846e80b7448c2ce8a6115c6441c2e58b9b0f9603b40858ae7164226fc19f886300b6326c82089ab1c9244443558f5e88df448c2ce8373220e172c5a987cb137e21a45a68c9104520dc42378f8d22222812573c58b23ba33a2571cae715462b8c57f4ae79f622b9c5718af495cf3ec43e98af915c70e5c1be8add8b962afe43d8e6e94c329847378add14762afc7d84adf97e22aca56eca611cde2a8c5438abf873621ec2e54a6194c22a8c1c18a8694c33ec41c18a3b95021f4c53e4a3991a2440c248848f03c60c440344a05910e172a4dfc79b0b3a218a4dac083140a2ba23b1c70b0e1a1514530475391ee043c10c8762828f23140a346d384221d7a2f9c7531fe517b646089568ad71f2c6ea4435886a0724234449b8dae126a041c877010503be3208a38812b2e342b59048810703bc2f68adf1196025431c887b157e) (ReplayFast.packedGroup 6 0xe3c53a412b863a31dc5bf87cb0866457413687df071201d43f589fd188a05fc2a58fed01320cbc1dc812b0c9626a434a86fd1f3d04ae63b8b7f0f9610cc8ae826d0fbe0e2403a8baf188a117418e832f077204ac4ec84548fd711741f585bd024604ac5d7804887131f7c41c8c77086631140bf8b7f0a960c747f6809907122fac47f898f0fd61e8c03a438987122a623efcc77086631140bf8b7f0a96457418e8fed01320fac3ef8027015223fc47d88f71266251c488891f1256287c5c0894f190a0e2c06889bf0b8a056c03b82e910e9253e0f9894f0439287e5868f511c85253e219832f0772325493a492b96fe31dc2a58433188a05fc18e8fed01320fac8ae87df004e23ec48888ff126623dc05480c10ce616f46c880d107162f5c0f98073043a02cc3ee8a1f12562c723efc343068e0e241c5802903e6390c47f8b810fbd02664a78a3f0132025c1f5843308cd253e4a78a63024e289c5eb8dd7145d289e43d8a37220e0de451549d98e6a265e3288874929f013c025806d00de01340358ce7223a28ba059c7510165238e1c783eb11c628445148a131f5914ee4648eca89af0c3c46881e51fb212542c08ed28983019c03186c08943128432b850b0a76331c2b784c11e0a135a4a4c16b17551b262c886c90e1522fe2968bb91c9921b643986588d9b00fc05f42ed888e0bb42928856893b127428c43e38d9a0f8a2b9c56f0ae6195a428ccc70cad1f7e499821c8f3b3fd445a447f8a4a1fd4353847e8dbb1a640b591908997007c26546638586066c0344619904e1f0c142914c89e721e443d836509e63eac24486190f3a0f8461e81b70cc645fc5cc8c4f130e22ac060822707ba0ebc1a8461986ca13cc7498fab091221dc1f08c59187a06dc5cc8987044e192446c44f390ee1bf4244804907c2316430c86630dba13cc4f08a2714ce2a8c5a28b2f169a265c64c830519de394442187df0fc215a4023897712f2240c5cb8681029a0f9a279ccd51c3221b45298b25167a2a644e6885109e619fc3c588bf10863c4c32b46dd98b23d9440687068cc721e4024813110f6198a30ccc5909120f840248619143e276452f8a9f16822cac5ab8b490f0e27a439a86df0dba19fc8798e51120648c447b4619809221e430c470790da2cf230cc1b70e0e3fa436c8985165d12261d6848910f2233c43b8c3910f601245cf8db70eea31640db80830c32227e3838fe90db23c64597461997320c8c0db8619113e3b3c5a2489f86461e046538c13113e21b45298b25167a36f433f8659101a372c6f4815711bd21b64c287dd1ae518660988e430c1e21b2244c3ad09121e043ce80491292316461e8fab14de2d4c3d18c4b129e2d047218b2b169218642d687350d85253e024845d065e357c5298b25167a2a6450989cd09e6203445583dd048e03046a38e190cb2195c4a785d71fee12742ba4c4b93c22a8c5a28b57165e2d347b285ad0e6a21d449d8cfd1932351c2eb86590cae3db410a84a30ade02ac75a4b5389121e74024894914de3eac62c87812246229c5a28b5716a62cbc5a6893b1e6d29be61e8cf714de1b2c8598985164d252620b88c3129236646d64489875a312c43c887710f6012462c8c3d036e36dc749860b1952089c72186491142313c06082470912050c07685f8989f31640db8c3d0c16313a654ce93036e33c45cc4c4f9f5636dc2e98d7b16222c0c7968b0698970eb44618b9e9873190c1d14c07864610f47c94a6f96561b2c59b49db958629bc5638e3b158913ae7218b0d165638ec58e414189d6050246ccda10c1612dc3858f5d0a15116e6d0860b180e311c22d486d95062b446788b1c906f0ebc024864701c6313c7c647758c860eb46a587750802236451a824707b233740f2849f2076006434c901c906b04741d881e5092a12448a182bf00d2067c0cd873309f64062265c7c30f8e161429744239cda20d21d4c42300910ad63e587fd100a018c16282bb058e0d5415a83d31f3210941ec8c2313e2022c05d8e1100390ad604190ed213a0f820f3c3d308a2113c00c413d8c8621dc43c907082731e7c46585a7056a04e4033855f189504e615a813903ce190c3cf88cb11420ea42fe813d13b60e621d4c2b50272190c3cf88cb1142079c1d48ef50b4e003c43b887900922e4c36081e10e62018c62584cb1f1620dc00f8ca9011e387c1ad8d54906f36dc37d8e0b02290ad665788cb0b4e190c3cf88a103ce3dec09e87310b0e1ccc09c83a91dea21dc43c80491b6e1bec04581c3037a448441b811510da1fc482d413983ce190c3cf88cb1142169c15a85e502723dea15ac8cb0f3e21e443b81e70c8622842d384c5099230e41cc8139027a42d488a8731056a37be047808b0df50ad68908ef90a5e3f3441b884d056a1f1a61ccf55011e162489041e78b4e232c3cf8643006a21dc43c81e690db169c4658c391aaa21b238fcccb0cad1af635688c113f64a1435e871e9b9b1ab446092851b723b042af8f689aeb03d40788b7a99d3035405f4c9d90ee0d9a646c43b039244a263cce4316562cdc58e899d15a130362d98d0a886303d42184c0995e219e457f4bc99182005a5d7c8230f852dbe25d875e95bf2b7c624866b0cde160c00c4adf82d62eba56ec417143309941a7461395f60fd4721887b15a237345e4410d81a2001c086441b8836)))) (q (q (ReplayFast.packedGroup 6 0x2fdc25187b085af0a4c145816702ba148c034408d811602340f3842483b31fbc00788c705d22aec45b800f16862a8410b82d7001e231c765840715d20c741ee8365163e0d045bb8bf90b46003c2038ae9063a0f744638ecb161e1fbc37f8347150a030431981d91b2d0d9600790ab15d10ba620b88b685af231c00787350e6e2d2c5a8879b055d0a967d591591d26142c690426992ea1462115c6911d45012e0258a2e843b0f745f9420d8d56143a04dc40714aa3b1c45b409782c201a2037c8c9080e3e8c76388b880db0aec4b9406b84361d7a025c09714c6026c1c88385072e0e6c5198a37147e28ac1158a47009618243068611041a290c527804f86ca2292026c4192085012e04b8a6300d601b4026806f0096013c10e8cf50f1a221a115c09714c601ac036804d00de012c027821d19ea1e34443809714c6026c1cd8a2b072e28fc1c28a37072228cc11582a50c5e293a12fc417234d026e04b825f14c5025e04b8a67043a01ac036804d00de012c0278cf5001e09a452f4097812e297c035806d009a01bc025804f043a33d44c28a52812f0b5c51f8097146601ac036804d00de012c027821d19ea441c43c887b14564abc52385db146d025e16b8a3f012e026c3cf8c39220e21e45278a2b148e1b4476c42d785ae0df447c42d793ce21ec174422b841a08aa10ec2d704390d9688186ab1e9d0a9630b861d0c22290c1528a2a85af0b5c3c98a5285d310dc51b42d790ee298a157c8230fde1f0c3e0886510c638cc170854f06262fe46f042a59c2a291a151c2b91b49097e026804f00d601b4037804b1e46339a106c6150c1a083210ec87710fe298c51e8a36841b290c0718a2a806700cc38641ab83ba1c9c42491c683130eac7ec417f941a05e614583d8821b0434342868311fd043645588a707f21f9c47f40b78c6e3062056c0692146305a04cc16515bd01ce851806909924a12014c5e51b8642da002c6372085000e0018005005204ac7b580ac805304ac55080058dfa0fac4558073005237dc0024029865e1e22002c31d013202b401483eb115629242a5820d10ea0abc47f89470dfa0d0c2e2869502f219440028a0305464732039c0ad14920abc1f588ab0a9600a40398099063a44742528391188a0d0c6fb903d016e17140864179815a292415783eb1156152c014809905ae296a0adc645028504363288694816f2924095831d10ea097c3d5915c81670cbc08640ad863a0fac1a388ab0312009c642812b016e1714056815b016603420adc3eb115629242a58099063a2434489891f11d60a947f683c7088219440ad40b7863a0fac1a388ab031229242a58027190a04ac04c8875016e0e4c0618a2316863f8442940b7863a292403a87a307d60d1c642812b065e02dc5a1810d87221e2205bc3eb11560624524854b004e026418e8bcd149623ac47f89251226251c08691cd0cfe06aa039c12b01320fac18e8a49115637444db854b016e16f40bf868500e632141a3802711d623fc4898947021a02ce1c9838f154101ce0bf83eb107237444db88ab1492152c04c8685005223fc4a381790ca224cc18e887500e602ca0bfc0b70b7a0fac4558a490a9626dc04c832f043a0f0c014817f072208c46fb86fd0d2905fe10e83c314921f741f588ab136e37440bf421d87720cbc0958839239102de04c812b043a277441c8b0f1b7a24dc48f83bb06ca0fac4558a49063a01cc05b82e9068d08761b2883914921f744db83eb1ba222ac1e1807302ff02dc0bf89d702f207cc1da8942816f00a452487dd07d622ac2a589b71ba2026418e88eb11fe08344928933128e21d410e8179016e07cc90241ab87760fac4558a49063a1714062887502b606ac1c443c387d622ac524854b136e374404c831d190a0d1c1c98027031223ac47f89251226251c08682e98b8a031443a8389087e110417487d087134574622838905d10d961f5812b107222ac524854b136e374404c831d0c96048c342882b137a280c47588ff11f6244c4a3807305ae32141a3839302190b5e1f588ab0d0a29242a58099063a0d943b9417987d60c741e189d705ae05e23b9c20d10e90a8e52485bd0fb60fac65588ab0ce6152c37e8099063a2fac5eb83431bee1a540608e231e3a178c498863b054600144f588e304390a8e2a5809907d60c74151836510e90a8e3a287db05451d4639a8b168c63288c4ee8b7a85473c743d582a286cb194478a81f313ad0a8e2ba83c6841b0abc88f80b28257049c095820d15ea04ac1068a8f128a2842106c00306ca21dc31c809907d60c74197887b220e0de45eb834301823bf41518a11164a18c45098d771b5e10f4106915c8c6337a459e420d90f6441c1bc8343015205ec1068beb18ea23943418943115a1f640bc82d506b90a8e1f5831d06f20d0c5eb8beb01322a2c53589ef15362a546d7843d018637a48ae82a303e615d446f8683125e22b43f3821c86f30cbc3b98a8b06f229aa281c217152d0e2603b815a86cb0d9443b8389164a0e247f38b0687130fac451838913a22c2450b8b271a36140c45687d30fce1fa404c83eb063a3a7c52587390ea215d48e683e9207d0e2609583eb063a261439a88751c3a0e2458184ef042e1e1c7a28346871316b45868d51119a16b46db83eb11460c7419783b91f56194431883c3085a101476f8835190a) (q (ReplayFast.packedGroup 6 0xa8456882f902561efc2969243104e21dc0018aa5010a0394034821f1c8d058e43d804905422b4417c812b0f7e18f445186730cca22ac1ee83d9010641b4001902b075a2a92095c65110f6012417c85fd0f861f04292852d02c601a42a682b705720a2c041812b06aa08c2095c083010a04ac5524163809600dc43d804905422b4417c86510f8214b43e18633121e2b2c39a85fd10f22b144d881770d4a0e2404186470fce1fa447b816303de32e477180e52401058e3528063052a058c693866a871327b41498eff01b60e22328c63310f601241508ad105f217f443c87cb1c0e1a9488986470106059465f464790f617f4024909d15823bc4118463390f601241508ad105f2209431988d52256467c29586a50cde18f44b9463390f601241508ad105f220942fe8ac9158e19e43198d530f8118ce43d85fd15922b1c33c88790902499c19f45fd8c6621ec1508ad11196012431c82f91c0e1abc2f181950bf918ce43d82a115a2232c024887910ee18cc2d3863515ca0be44318825063118ce43d8fc30543228c43d82a1121d178643d842518460f4a024c8a310f6243c2f0804b10f621e443b8ac5158626c44878633154a2b2c02481d51591012602489db0c6b441c09c463390f62b2c025890f10f618cc43c8ac3158a26c40ea8139159118ce025887b0f3e21e45628ac31362243c61c8ac903aa2b2a317c58b0df5176e34c802c8b8b2acc57a8c77168916862008cdc865b00dc19644ef954213bc5a1454f80ea229a291c64520a913be5a892c716951396851889d1899129638e8ae8890f2ba45a58b4325622b4a220cae915b6409c56c43eb96be2d545a58b4315422b4c4068d18809f0794319804f208500ee8868068807300ec01c83c390fa35b21a6c2e112290a66442888d1ab22a7c4ef8b4084cb22144458f2322e9013620b84151d0900ee01d8039009a045e4428b70809b00e41d5863f01c628c462983dd220613242f48673111222ac5cd403b807200ec468826507d500ee02684a50b4200e47af86ab07d60eac220804d094a1684272803b07863d7c2a985610c8a079489f873100ce13bc24384fd1df2070437d8143022e208c72f801f2135045e1a68299022e137c3bd820901a913be01c8d6289cb0eac1e1804d094a16840f286450e623d7c2b080390802124422480190b16358c431404d91920132252c645220628c422081e500720fac82184c11935110625291e7088112961d586e70dd200641e18441a26a00e41f5c3eb1526353c58e43eba04e25a444443c38c8a07942d384d72085013620b83ab03ca0f0a01cc3eb146200e41c2804d00ff2b24561861700fd0fae01c8385009a2b241ee841708262b541f5864717e62b1a1f5c039070a105c56a804d07ba31bc455407f99762b2a026c1e50c8a11040268a311322440a026c039070a01fc4688ad10f2a0fac01c838500fe2344322804d10fa2e62220c039070a01fc4688ad10f2a19140268ad504ca2b0c1f586e5158e428456543eb95863c3c562407f809600dc01c83850c8a013456a83ab03ca26c408c8265158601fc5689043009e0e4c7ca8497062226644828ac684cb038c5188413222901fe01c883907d60e141d58645009a2b540f2807f07ba440c2d08ae70e6501fe03f8265134612442bc81c3208a15f437384c10e650fae32281e507561cc48ee85a1220628621e3c4fb0e610f0e7f188b700ff125c16089a2807719140f288d1208641a4248804f241a070c37d40398076182401c8a910c1a2a4c30b8a9703ca01fc821804d15322a7c55189851e5d0cfe284865680ff00ec30480391522185c54b804d15460eac3068a93009e19cc4538d371531013e2d3906909ae1baa026c1e5075623240268adc807700ec03f833f1546221c1d5834f043e10540348c5301822a6401c878f153e1fe462f804e867f01fc01c83c715322a44545811907860fac6af88a7153e0cfc43e80c71e96256c54643eb95322a443398689152e079432290430c690f1e6618a988787012c01b8a9113522a5476f8d5f120901fe01d83ab06a203540608a99007600e454883ab069e082c51a82211a520af40278b8f153a01fc54f818918be2a5c551805b1855013e2778a951522013c02f85d3152e2a8c3398f1a809f2a4454a84ef19ad00ee20b8aa322060f7401d8a9d110e2a643c0878f218e2a7c41185a30fe2121a01dccab153100e61d5863f01c628c462983dd22062e3455140378072288c220803707d627da01bc4410072288c29183c3078e013c25289ff006e00ec70a816f114a281c1618647141616cc2fd43c3888200e41e18a22809f110401c8a23009e0f0e1e189f2809f00e451184e5140e18544f58611141e182422084a513fe0f1c07189ef070a013c4fb44e5888212944ff83c70072288c27289f31c2a148e4f5839b13dd110622089ee8a1f31ec39844e580720f0c51144a5894a27ba220c0390882288a252c03914460e5c220cf2314250f1e4f7803914460f1c3c98a12887f13943158504878f280c01c8a231b4600e451183c7070a22044fb43c7878e00e601c8877142d0fae1c289ee878f222451143c3872227ba01cca13007200ec616878713dd0ed602586791baa22ac32b8659056214fc0be903c8753012431c88c107510526192814887272b0c3068ac48713058c05f4365902e) (ReplayFast.packedGroup 6 0xa4404490b5075203ac6ae91cb13a60bb43e185251a62198c21180ba811318d443c8877005a4a242ed92231eaa00d41cc404190f221dc016804910f618f402082470112023c41b80ef015e04ac33985df0bc61314072808500d2381c144821f0c32391a095c87710f20224047841b009200b441b863d0082091c07780af10f631fc09b8b19162e04ac549413790ee21e4044808f0836012401688370c7a010412380ef015e21ec63f813714fa29fc535812b844a3014403812b010504de02480f710ee0224047883710f636ac21b8987215e0d8a057cc3d07c202bc0db40ef8d4620ec4cd813e815f261c113408f811221e443b802d10f6023c33986a30b8a02bc8bf83e111e603765c08612815f21e443b802d011e42f402086a30462020c1458ed10ce6022443d8e0705ea06ec50e8b8f10923e64332824f03720f741219225017e035c4558c7e811f022443c8877005a18f41238041009221ec2f180c1011e02bc06e80430106012443d887708aa4a4461f8f9e81bb21e443b802d026e0572057c8f322fe41f41f0408f90f221dc016863d0bc60224020800f0462020c095884902d647a4698408990f221dc016863d048e010406e808f0462020c87080af0bc6022456f8ffd0f3e03ba057c04110f221dc016863d048e023c06e8231010643844a4923d088e006429586731da242f4895919311e61f2c45380ae848f1a8460b408f81ba21dc43c802d0c7a0eb481581b7106e089c020887b011e020c8bf804910ee40941c1816395362a644c28a9e811f21e443b802d0c7a0eb481580dd0802352c0448247146a42f42ee83d9058a087c45f816c808321e443b802d0c7a01040478295011e0a8408886730a9d044643c8877005a18f441880670bbe178c89c84c51c9e02ec8318287043e1782047c87910ee00b415080410c7a20c40889107046226d4047854f0ce6058c2ef408f8f3e21e443b802d0c7a21ec047859d06b6093c6aa8f21057213f4262816d050e38b491242b98b3a136c2c4816d10ce0b14912411180821e7c43c8877005a18f4418806300ce044418888cd006a08c404190e1129207a418580190b3a2064435411190f221dc01682a100ea18f445388a90ce60f748d181110bc50a8602082f110f221dc016863d009221ec5a68b4505422af461f8aa2854320dc63f8295875a40aa020c87910ee00b43dd887710f20bc40168c3d0ffa448c31e883100ce4604024829511e646dc03888a711520c6c87086730bbe178c56f84b7008213140608ffd01760ec414388a1147611f4164820b068a1d841bb8a98852b21dc43c82f1005a06dc891863d1062019c0248837044e261c1f083ad2206229c1a8834f0ce6087c2ef84c50109058e67d9112825721e443b802d13da0bd4504914d02ca2b7c0cd8ee282233ff456f408990f221dc016808900ce149484f90fd1aba444c72985870abe2f0c2f38b7d0175022643c887710ae111c224801922f614ac917404990f221ec43b804915aa0224095802d0752044404180dd1cba003c8738aa4825721ec43c8089010612044878acb0e6a13a4025803710f6012456a800f15a2243c43c8ac5158e2b2c6148877073a04ac56486d90112020c240880d136217b46e686f7159e2b0c5608be51e6e047c49d832b045d04ae43d804915aa003c43c8ac5158e1b6443b808901061204568890f0dfa3acc565812b154a044456180c98c160322088c87b00922b54007890f10f2005600a863d083a3da46d38c16802b18f400a4089921e21ec43c8ac500922b540078089026e21dc0748aa502ee0194031811115921204095cad113622b2c1ce812a826f10444c480988257012c01b8735101a21d4525817105a60c847b68b8a8223003c7d28bc91001022643d804915aa0444339812b17923a143ce90dd112611fc0448c17158504ae01b887b00922b540888673026e2b040748aa5121e003c568880d10f22b144d8887705e22b3c240873d10ea0c8418f839d05720b4c64f4111806e21ec0248ad501d22a941dc800f10f226c4487887702c60a545638481025604445678be50a2a0c8418f88e511c2250c49c82a11c562b0415ccacf15a2203456580d918523d1c167823c85432b4440687cb062e0e745e3922a822321ec43c804915aa058c14a8481158a2b1c36c800f15a203a455283b910ee1e8c5e48b85202e2b243e08e2b022201a4560857f05b22b0c35a84c90ac50a56007887705e226245c28d5c82c721ec0248ad510f221dc284812b005a0bc4292815d91de01a2095cac5158e120436c8656809321ec43c85fd1592499c0958ac7090219e419f804b10f617f4564812b158e19e443c84810c66243c565873500920a8456882f924ce26c40b1808303760a2c1488019034605740348537115621d46ea86590fd202d40be912e82bb18cc43d804905422b4417c8163010606ec148801905260a2c2fe8ac902562b1c33c815d11560f741ea82eb15820fd455280e5171106ee3e387c91c0e06ec44c884882c721ec2fe8ac902562b1c33c804905422b4417c8c05158208c40b18ef11c0e1f1a0b1c231146a0eb4877412b8c6621ec02482a115a20be42fe88a310f2194431e812b22261f1c33990bd11560a2c83680831a5e40aa095c04910f604ac1508ad105f221243df816323d20a546e28082852b01240b18ee310f6))) (q (q (ReplayFast.packedGroup 6 0xb4024887910ee0e8c0398b208747005c43c88770cfe22ac1fa88f3119618d45724115826e023a00bc879005a01c46db8049001e005c58e8fc51c85005e1bc88c1001e02bc43c802d00e236dc024887b10ee0e8c00b8114874720346db918110ea018418d8133155a26b4267891d18521e0c6ab86d9045e24ea1bcc8c110f200b4113c0711b6e012443b80e91a92350c04140af90f200b4038804910ee2c2457b822714fe18d4098837911822a6c59e80af023e2ad46a48b4686f321dc0168b09044e29fc09887071699089e43c802d10ee2c9c58c846d0091030e088808e815f36dc4e88b0915ee08b454d407180e202bc31c80c30f3e0e8a061c13900e102be0388635015e428c038804910f221dc0618b19156a29fc696822715ed030e05790a300e2030c113c311006a04f63cf85a7073236d42c4813c818718e41b0804910ee030c39a91d715ea34b453e40c390f602bc3398071005a012443c80c3044e303455440c3801e199c18d80c31dce38e2061c43718ee030a1b0c879162e2ab40248879187e2a4a057c63910f221dc2ef84b7015e2c6458b8aad18862a4a057c0710c6a21dc43d8879009200b403886390bbe12dc2f180c1015e3ff41b08aa911220f1c53943618c72178c7fe887710f601240608379156a29b454480f7070608d41b083631b0e10b475843c781ee0f1a1bcc87b06f2012418d83c701ee29ac6bf8a7c878f012418d834306be35c41ee842d07aa020a113c639005a012443b8b25164e2abc0a4cc3f152902be0078149015e30d436c907d155d0526590907d155902be21b845d001e02bc0618fcb155e2ad44d691d7156616cc7c185ff009624cc0a4863511220d8a0a4c76720e61d7a061c3a7157902be07b800f00e641f431a8a6c80e72d345a28b2f1b122af2038c639005a012443c8877018605240db83e100e223cc1e3831b06ea19cc2f180c11f9e02ba038c4f10186052443b887900920f8421b81b70c7235a403885e31cb2089c07b8cb706fe0d8c041822900e61314042821f244901c627880710186052443b887b0ce6428c2ee917f005a21ec6b288a7131601d41ad84b1232513c603880c3029221dc43d8879005a0f840db863900924a142f2867321460f1c0718227196e020c204917f114e01d414589d308490f1e479831b18ee02be5a68b451b0a2cba038c14910ee21ec3e580710ce6229c8bf40718c72052450d87cb10ee21e40db80c30092177c25b80af07c210dc47980a300e2390c5a68d571689052631c85951182373435688b511723f9435e40c393f621dc0a483c713f60eb443b88f306e6012443c81b70762089c07b831b09e227445a48b4d167a1f743c8821714ae344c39d873907fa0fec10b89c7068a0374061813e89e3449402443c790ee27ec1e39181193a18e446788a10f02012443d9221231a3e5c68a8b3d168e01748d888f2878f171431c88cf114227ec016804910f221ec43b80b70bb60f1c50a84f11e4e2cba278c50910ee21e44fd81b7119e18e402485b309e24a9c39a8ca7010630fc3ba88f289e327ec43b8879036e16cc0248235005a04343c088cf0c72267c3b687710cae2d142f0867319f2177c2788f5e878f08d40db8781119e201c8ad862f133e1db43b88b450bc233e40f283c70905178607b83830ed1176e05b887710f200b44fd88cf0c722d245a68b3d0fba176c50a915b114e18bc339925f0bbd176e45386730bbe377c92f45c593f621dc0a4ca9f1f2e2a8a086c89f036d00de01b81488097012c08645a9809618c22bfc04b2079116e01b845a8aeb00dc02589048adb00dc0258d748a9b012c3a944e9806e012c3b144db80962afa02ac04b00a908be01b804b045d043e025810e8903012c2d44013809600dc009447f806e012c407447d809600dc4234455806e012c7644009809600dc0044423806e012c7db441b809600dc77d422d809600dc11643ff809618121d4c03719710e7601b8ec28557012c1554389809627d21a5c037069500c60258030861700dc0258bd085f3012c01b8fd285e3012c1ff42ef8096379a176c03700962152175c04b006e48ca16cc037009615d2167c0371fc10b2601b804b200d075602581d4857700dc0258ec4857300dc78a412f806e012c09742b5806e012c38942a1806e012c634424f8096341a123c04b0ad9090e01b8f5683ff00dc0258edc8377012c34a41b9806e23a2006c037001905fe01b88e682bb00dc470413f806e239209bc03711bd04ae01b804b16f1049e01b804b120d044602580371205040e01b804b11d901f601b804b00f903be02588ea81d7012c47f40578096015a06ec04b11f502ee0258b96811f012c47b4089806e2372020c037009631ca016c87910ee00b443d80410bb642d49448639011244e4727808f12e60b1c16282bb07a64a241779225098a05b2047c87910ee00b402092890bb6022489c8639216a216c7ba8139011221e443b80410bb60ea443d83e103fe040c06e811111e50226020808910ee21e42ed9223005a18e494490b50752023c6b480af01d63574042852500d2087c211854c815f21ec43b855f00d20b1c162834f075a0ad2047c041011221dc43c85db244600b494490b5075223cc09380830dba00641488a45011e157c03482c702fe48f470882f31429023e43b88790bb6488c01686dd0032) (ReplayFast.packedGroup 6 0x4ce2d9802d10f200447498049115619641ee814b07aa10b40994139802a21e401680111d260474024831b011216cc098832f02923f7404188751bfa375445584f522da196432b853f07ba023c0a583d5085a04e20a4c015023a012418d80890b66360c0088b308263047400b80150112004433986790bbe12dc0988b30827b0a2403441318a063f6c54b411d811216cc016887900223a4c02488771666342400888771666022433c8a7f220e2cf46af813081930c6c7738c010e6a3e8200bc011005a003c7d580150112012418d832f10f23a4c43b8017220e49647ee808309ce3b9c39a8a7d1f522c1a00bc011005a003c7d5801510f213ac6af8011001e00b47d5801500920c6c43c8e9310ee005c4e88b331f422c2200bc015005a21e42758011011216cc024831b10ea37a43a080168113012400a802d001e21e40088e9310ee2c8c5938b2f01123eac5818fa914f2441c595898508b5022600a802d10ee2c9c024863d02922c9200ac02d002a2abc1d68089089600440168015160621e40448e930092441c7e48a788113003c0168b2f10ee3c9c5934015802a00440078089075a01240648b3b133a2a1c324810109e5032600780110112012443b80c90c1213cc08e899d1879047600783ad10ee33e4080d07719b2038c76a90b8819300b40078011011221e474985b3009222144d58cf11bea2f4c72180c901d23e3c07186410e523962074cfab1ade229c45586590cae1f943f1817d094615bc02b82688193012443c802d00223a4c678887719f102261d688790092221441c91072056182431e808913562f4c07b85751ba50226008800f220e012459d899d150d010e51a87c2802b00440248ab1002a441c4ce8a6c802b003c43b88f2801f21e40168011009221ec43b800f002a21c418d8323010603a40f58aad15623e74557899d14da192402188c3076222843c0929c8087012400a8323010603a418d8877001e21ec021401590f200b400a8db710ea21e443b8071002200b443c8db71d2621dc024808913a22ccc5938b090c16099c33a83b301f61282044c00f002200b466680490e821cfc39a801796623ecc58389cd0c16099c6238ced01f60e7200ac87b002e21e443b808901d2032400a89e316310056007801110f221ec00a40c98c7a3d841d78f62811321ec007801710f200b40088e9310ee0124064887500e221ec43c802d00223a4c43b8049019221d40448437078e3472044c87b10f200b40088e9310ee012406488750b7a04044e48b3315622bcc7f7813901460dd453480fb121a3efc0448b95068a0fcc068410190ea0124442811d02022f4c7e589b8820321d40088879005a3a4c0248877020204e457b83a701f60b3c59e41398e821cfc09b80fb026748542ff411d90ee475a080c10106ee0dd45474101814616f41ae835f03f603f407d810115ee2e8c5474101921a3efc057808f01a20d0c1a283df02022c9c33b90050cae0564255810d82fe2492080cba30111032606481010b6616dc2da8b23138a2c9c5789035165629041d383750712203411c85f50bde3efc0578591026e023c671853d0aed04064e08b1516262c645778b1d1bd216ec21b8a41074e0dd411c8fbf026e05fc48d80af011e164c33b870f1cc2073408040af87e6155a00bc00f10f200b4008804910f621dc00b8f091b6e43dc64e8c79015e27045898b19162e318458d8de90b76372c79b8809026e10d2057cc79193a3c2443780af0b662c9c59487830f9a39546758d391789032655685b3155d02be59e8b3f09f22a6200bc01711860124216843d0136020a00bc879005a0044749804910ee21d405780171f9201c2057c877230243dc6f58b08802f003c72188c310f200b40088e93009221dc8c08ebd0ce601c400b83ad05d2226c5c24017802e475a038c7511631005e00b8a9715362a640648a94802f0ddc5f58ba306be2ccc5938b3d01f621446434011805a21e443b80711b6e005c00886f5230221d4008800f00e2005c24486f5193a012443d831b03d604cc5448ab90f063462008c1390092089c11a80af005a005c467887900e236dc43b8643002204641d8811d03ca441c721878111e6203418d8be5021a13ec7af8731098237bc4d1831524fa2e4c24a91430aa60f2c4cf87c7167d043600b8011220e07941d88643015e233c038887910f6120c80c915f1bb620d424a834d07b500461bc8049002e00b443c8877006a0044086824c8023190c467879f0b4e00441cc813d0632161c245873086f3089c09c80af002e21e4038804910f621dc5808aab06360ddc3cc910719a5089e0388a91015e005c038802d10f221dc5448a9315463b7c6808a6b220e3e5c2754139815e00b400b807110f221dc55a8b2716122c6468d8d0114fe0ec45a6801109d6428459e40af802e01c41d6801109e5005e43c802d00e236dc02480af002e26f45768227162200c409c8aaa844f01c400b804915da02bc1bc8aab14d22a4200bc0af005a012400b8af1044e2abc5348a94844f00b41d188c110f2089a1d1c02d15e22714057887900e236dc0248b2f006204e45574017815e21e401680711b6e012400b83a306f22aa418d8875078f1cd457a43a390f2005c577802d00e221dc74883a315523404539863507c10e8e0388138802f01c400b83a3027304e427943a3802e)) (q (ReplayFast.packedGroup 6 0x12be0048b2d152a0e145638a9500122cb4592879311020cf61328886859b00245968aaf07222a5211fc75d067a22a2040c081047d06964408038830f061c178418180122cb430b861d160628c453c410787be0c741c68c8b068622241e08c7108ca3efc231825d03020b340d280a9020d122e242848b06ad12ae0048b2d1e522c92253c009165a12861cb8a9489130024596861b090700e453c447b8f8e1f0c8ad858518f911b6411886681b7177c2f184c901b601a2022c735101a1e443af826b1ac2210c25b80451b81116e739888a88af3ce4587444ba32e386a111c1e507421004222849111a2088a21ac0c717590fce286867d0cad0f6e1cf85a50b3e042c51c43cb8b4e410c1e3cda91b490ec61908158875f07241d6c43b08c90e8e7da907c873b04fc4b840a7814e0d7a1ccc14f019e05fc48941ed815205ec0ac4195832a07b21bfcfdb0b9a11fa0b3c16707a90dee34085d302f619621bcc18306ef011c02b897c8407080c12543759efe12421b0c0c5019a04521a6c1b91de50c8e57d838115a1063e1d587208133105c29d8ecb21ee2ffc04c832322de369c14590fb031e11e40a28c5286473b2c5c28e7701ca11e45c88a3520d5026635180991d09050e23c814286330adc6d3431584ca0c54462888506322d046ac888886330b7c071888516e645c218acdb904c90b7e0248b731af90b7635a8da70d460a242654265910a09945108a4d1d01099616f8611152e22145ad8a2505ba2214512803916d2099216fc885144a0b7c18a8a210072439218acac506f6435a17dc4e30b3a141216fc88516b6289416e82a914410b7630490771876038c7c68457140217940cf821f099201a2154cb171e162a4a152c00d12c50a5640a82fa8507204c09542698f0e2992126c19d169d089e0fc81fd05bd07ee5fc8f1683d728d43e441c78f9a2bd20a4c0850bc504e64579249170904ce58b847b15dd04c620b8ff8823b15e414140e98d6a1fe42648b648193307c45e8da706222652044ce610a72159c05d82ec810f03840d040738c7e17a2038c73d101a1dac2b78e5a80533274014404994fa185458b402fa0c63122016cafd18ee2aea014c08716a1005e5ac8cab16850056161821f074203541a840118cbe196c15c867b01b9003e74a8aa124962b4a004c879005a0044749800f002e002400a8b3b0c9200a47d582dd16222f8c61b8ce111b203b40e380c1112e050a014c00f002a21dc00b802d009200a40394015802e0054008802d009221dc01789c916462ccc57985b300e200a40188ab080e321e401680111d26003c00a8049005e2bcc00b8b230b6621dc59989c9001221ec7d586b9114e00c43bb88ab0cb2195c32487cb15620f740a58509075e273c1ea8c4907b20d441a78459056e081406a915f00d2130c27684b4805f002400b8011001e005401688791d26012443b802f15e22bdc604807115da182c064805f155203041d78d0306a101c600a802f10ee2bdc00480490c8200a45548af5187e2a3a017c017009221dc21b802f005201c433c8c77135a2ad45598a890fda136a038c029001219040168049155e31dc257907c80530024320800f002200b4014402f802e0024008800f005a3eac60288a7115631dc1ee83f707f200bc5578b03075e182c6828350805f00440078015005a3eac45583dd010621e46db800902323a4c43d86590cae052c29f83d5189211640d1802f02b2248c492891101de033c0158c20805f0044016800f1f5621e46db8017009221dc19380fb10ea099c0998b088013005c008800f002a00b443c8e93009221ec63f802f1b6e3eac8ac8cf114f229d453d89a5199e0a940748008805f21ec008801510f2003c63f8017005a01240388089005e26745588d2d15e501c643d8011002a21e40078c7f002e00b4749804910ee29e45398a7f14f626942d986790cb2195c67c8a7d0a121cd47c18d811baa3b9c60288ab094e1f2c3f3832707f21f040478849123e068c0ac402f802e01240168011002a02242d980f710f23a4c43b863d023a01c433986790bc6177c5998af301ca13142648735086e0dfc0428069194e087c041802f2449047657a898716610226591898715e101c607b85b3133a27245998af31662229c39a87d30fce1fa47738325064e17fc455865709a613441fc89e4802f00440078015005a21e4749804910ee270458a8b13163242a45778b21086e005c53b807106fe074c730883908d211942c782f705520fe43cf8b17114e012c3f387cb12a202ec4338979100e165c112897e802f21e40078b21005a00545778011215231dc5568119002e189c014cf8f01c600a472c401790f2003c590802d002a2bbc00890a91d2631dc55683af162636dc60288ab0cb2020c1ee814b1e750056007887910ee00540db9107002a005c038c879001e21dc0db401790f2005400b8aad075a003c5908011005a42a443b80890c1218f46db8b0100e21b0a044c879002a005c14a8aac802f005443c8a7700222c54016887716322c4c1978f3d160218f41b04015801e005c00a832f005a012443b8072802f005c31e802d023a02242d98049002a0c6c43c80111d262214098813917a603ec43a8de90e82229c4558657027e0ff41fd853f01b904e600a8011023a0124044813102720ddc54b85b300920c6c7ee808310ea) (ReplayFast.packedGroup 6 0x1afa35dc64b0d811ae632586ba8037192c00d46af8c963bb200ec64b003914ce32585328a5f192c29745358c9614d20b9c64b02e519be32586f2820319bc08046698cd20402335c66b020105b60b681008cc3198408046a18d420402352c6a502011aa635481008ccb1994080416582ca04020b5c16b02011a8e35181008d4f1a9c080469f8de2040234ec6e902011a6e37381008d331b9408046958d3e040233bc69d020115c634d81008adb1a64080452b8a560402296c6ef0201147628e81008a4b14b408044818a4a040223ec67f0ae101563c1893a80a3014402a42ab97d20aaa000c001090100ae015847c86f716b41bd44318db610c2291c38b191911d6462847487e73a9c1c840ad8c6e02b21b0c5ad07e5009e0138360811b337404644fd8a4613f2092c1250ad910664648418884700ac211452180ce1482338d1cf07090bee3cd82fa833316040cc466d8c6e260204bc293012d0126024815886470c8c21a42738d6a09ca1c9c39308bd199e91d83908cc72ecc171465d9cfe14a2328d111072119265cd839088e338f40ac41b5836a11c2323c7890ad1190e33681008c8319c4080463d886a067c2b4878b0c2118e607284fa8c6b0f7c1e0400980123ee222bc00908ad18ce00489b2801f0024007463180123532317c00922f1005e00480168c4f00248b243eb80120faa252c009094916a600485a8890f0024243444180121102277c00909dd18860048e7c8c3300246c946158012359a309c0091a89184600486208c1700246ac4605801245c22e5c0090b9517f60048f728bdf002482f45ed8012486a146c009051917a600489008bc300248f745db801248422ecc00916d5171e00491e48253002409445c580124aa22dbc0091a81167600491c88b1f00248b74589801245522c3c0091ded15e60048a248aef002476d4575801231aa1dbc009076d15a60048aa08aaf002459c453980122772294c00915f9147e00488da88e700245a8445f80122b4a21ac00916a90fde00488d2876b002446b439180122d621c2c009163d0db60048b5a85d7002458742e380122aea0f8c0091509070e0048882833f00245a5415980122d0a063c0090f4102f60048b5e805b002422e8b3916b22c3c3448d93001214a45878b39038621f45a58d4516b2117441c802d0202002436585ad07721a244ee845d0f4622ac66a83b50cb20f741fb908d0e6a052c1ea808f10ea312448f80b5110205640d18458805b002459c8b59161e1a2401680c7017a316c0b680d50d9902f6063819f086a212417180bc8387002459c8b5903e20e120cfc36d07222eb417581c305c6067c1ea43918e4a39ac14982f502ca0f642c090fc83872eb417582e3033e070a1b6c435018e0b8c17586710a4a495c83181c285d705941b6816c8387300c6248bfb038600620f8c00916721b2c08086c50a522d64587868913ba31dc60288ab1576020c1fb8435018e0b8c5a1908d05d60b2c0f88019017b11cc0b580bd03850e160048b0f0d12147c4ee87a3107231dc45388ab1a461c3438583f708be151405d857f072223c44bc87590eaa0e14550452980122ce45ac8b0f0d1220e45ad8b1f22f2147c7d780090d1227741fb8c8717ba151c385856908c106b632b865d035a3afa28fc1d10e191436863919c8a0703fc268817f123513ee31285e289f3142432d44f78012363a27ac309027e2532279c321094113c63e180970f810db627b8bb48387070c0df867106da02fa0f8cf7103e113b600489dd15d22d440ab814f09410dd61ba849489d70b64008429781be2d3a008c0110cee196a102c205052d10ae48c87a8833f067c21544c3a0c63a82255ce0100d10eb60e683ac8107020c57444a18a2a143408a40db9b4e036a241c9d30f8e1f0c212858503cd118605d90868157093c19084c2814f02ac053410180122cb408084ab15e10e462e885d910de16c4067891301de0ab41588760870b00cc012846104d50cf61ce851684070c8409f410180122cb40808390830310045c44101894200245968203067a13ac1ac838500122cb40c08100870b080c5918009165a1874241418180122cb41018b23082e06044458385152913ae4408ac689cf105c6f0410182022cba265c28b1b490a9e85180db854e036a0a4c2a7029112ae5928f291529080e54a820309562bc2261c5b710e913062e3888a894f212c42688d10ff2307c5fc86b303c6124c39782f30386162c00c4391955e2a541c884a684072c941018a94895f23442578bf90d6216943fc872f090a21a2257c8d105ae12bc60f885d1bd912be2d288d11c7e07ec4308e0e85af23441e388bd1c2e307a04bc29105160b5c00c851f0a52025a166c44718ad080e0048b2d04063c2c5574203859a080a253c88909432a540048b2d0f262c92246c7e70175122624f912684072c942468009165a34ac2468b2f0406097c5638b25082e002459684891606063c8088a78891b2cbc7f18b2a84072cbc46486f505d204c41628c648203040444541b3873e042c2468dd90366022c1b8887f04050b3654a810100123c945964101914600245968373059a12bc2508b03094e2bc454a839b14f218ec08044b183ca18ec10691031461128616684a1098212c459244c180122cb4306861b1626069453c44b180122cb465d8a948943002459684a115e1))))) (q (q (q (ReplayFast.packedGroup 6 0x119407780eb011e0b2448d894701fe2f1c13387b7070a1444251887d0186067c16d8c1a805714a42de85570a7200ac34584230baa0db443e819f08fe15a2015c5290bae1d6413d802a80671f2c23987d50fae172c000811509da18cc2de887301061f341718a2d0ce6197c0198b910182115430985d288ab2e443e58a2d0ce621cc1d0845f0ad203042de867b0ba500ce1b9808305c610342de8655040a00cc1d083690add00ce22a80330a5111560c986af043e074635380688067117c19281930ce621cc2de85570a72088403386b90cca05b424c803712f603740e88465006611541b685d709ba12dc25a465f822a020c2e587cb145a19cc2068473000213b432f869e840b0f6462482048d3f117c1a880c10b7a21cc2b48bb10cf7175c1b6875510fa34d40cf465f881a19cc2de865b176119560458205011918ce0418473085a0a34319865505c610341d08f3520d5195629485bd10e6155c29c831f0642195432dc88106d9195621d84390caa044482e808e8cab206c82e80eb011e251c09b827d0a222eea319c42d0b7a21cc041855703e2184c2b782e301960c7c1908c810d16108c2ea456f881a41ac605849f146a0d52276c0010c6616bc2d884730e6e0454276819f00123ce43eb85390ad21e1c6a3899f185e04fc4a189711dd62eec2b78c968ca700240cf8653033e08d42b44653933e18d63c385688c673b3423944ed800213b4239461f918e474a1f4c539025616a405d821107d10ec643e862e822b1f2c23987d50fae172c2a08001022a13b41d846038d3e14b400c45db8e6e2f2a2dcc8b7116a1a9c5fc45658a5227f42b44535842e15a2279c45f087a18d429444ed8e6e21d4233c5ab07890ec6239819f07620f3622f8df10ad10806108823904010ec62e584730fae00043e587d50a8204540cf834797ca0ba62d584ea822b0c7417182e903220ca41dc84a50656045418cc8810c5d0456294819f110216f42ab8539070a0db4643902f09a20452174c3b910fe12920c8c8c705d100062a085cb05d62ffc000414f863a3b32003c1bd02e500062e582eb0a821f2c29480010d4622ec1ee8007010610cc0c885e70bc6053c080814b0bb613247b441918a52020c1ee8277039a177c2ab863f03e2064465842778cd22d7408041cd9eb233ec94c866a83230e542b4414f9eb21544747866b107639e40c88d94800f1a8c45d83dd145a4374003801103e103a6171845f0c66180a008c63f182d001e2948007085a0a3408c86a310fe0042020c3cd1a4e19aa008c4730e6e002407484c90a12179c3db8ffd1b7d001e1718e290aad000629485cb05d611cc3eb87d50f9a155c29c87cb0d9601040a7800700f610e413b8011068e0b2c00c86cb0a5210e4175808308e61cdc0f8800108ce28b4206846b1b4e0adc046400183e2020c29482eb08e614e400040118aae1b2c294843901060bac39b8539076207c418c800189da0b8c13d8737000202bc07780dd124a0ae40e6801089db1034452431983e20bac1ad8467145a1034235831920d5119e22f85290a720b8c3198d0b000202bc15c80dc876301ec29485570a720d1e08c81d31cc21c342bc84611102117c6d5846508d205f44368de484ef1b2c04184730a7219cc33d8a2d01de037417189250cf61cdc008864f149607362798874802301dc3db8277057200441d88874800f053c2e582eb0082020c2ab852908e61f5c3ea87370a721f2c0e685130f6e119c339867b117628b407780eb07ba0b8c489894704fa001c18f81f306820d1c1c580d088cf020c23985130d96195c32d87b70b66052c136838504e643741ec41cd85d6010404185570d9614a42e584730fae1f543e685390f96119c27480c30e1e11842cb897712f604444aa814d0cb216cc30f81cd087606bc079845e839b14e427680c383a2073406144ed8d9614e438784610b2e25dc088814d0cb216cc275c8810709119e29485390ce619ec45d8a2d01d602ec1ee82e312a204ac21d81cd075a119c2c38308829f11cc3d2881d0012206c2e582eb0082020c3eb87d50f9a053c43f828c829f155c36587cb029e28b433986570b660f1643e8384829f1b2c294853905c60efc057814f017638a41ee88bb0ce60bb21dfc2e304f7161c2b4414f8d96000405780bb01ba04ac15c83ad19ca195a020c52908660ee42ab86cb0b9611cc3eb87370f9601043d6865509da19cc32988bb07ba0f12020c5290866155c365853908e61f543eb814f0772172c2a087370f961edc2dc827904f619cc33d84eb002222ec05d849902aa0efc09580410aca3da429a80e8829f1b2c40d881d0f4e1e940a7867b017604ac0aa865f10e60f22276c65909da21d232ac8730caa0f222dcc7b70cae09ec2dc84ea829f206c40e87a50cb605540a780c2808314a404184330fae1f5439b853905c60c74020899718e10106219831d078231c4020827b0b720b62276c083065213b2316c62d0a2a195a35fc4d10a1518b643a83e706520b620e3cafb038e2be22a0c473086a1f340ac449d80ea427211bc541039a1c24382812b0cae250424e410389aa259c4b5815d046e040a2a2c67f0b5a18b21becb6708be0df42b444759082151442140538c7611d2028c05300a1000618f8000835b21cc0d645f390e217ca218c1c9086113c639284f08c97192c37d46bd8c96) (q (ReplayFast.packedGroup 6 0x484294802902b20ace6d88568828f07c42ab85290de6051c1ee840d1962020a0a3c1591072155c29481f103a611cc0a2853911761fec60f87f902ee03941aa8569044228d400f81ef09f60e1431785790566020c8258e9910b2051a159c2b320021c44047846107521b3a0a3c1e707b20594299866f175237d20a2c1450df211940a286ad028e0b7620e841f0159051e74280e508fd05160a284650a3e02520a2c465012a14a40a387ef0aae051407186390ce61a8c6d386b711621b2c2b482dd010617bc41190a5056e16da16ec28b0a423e640a584f9217d05161468465028e155c3f7883908be14a429c86f303e2261c0e983850e121a8c6d3829f08d221f40cf8145094a121c6528de91bca49dc2dd823909e905163f782dd012a22c42db81450c4d1c2651688bb21e2020a232c47302b214a423284350e0f047c2b44653839206ba232cfe308be14a4310855708ca19cc3518da70d96194c1c289870b663b9c0f88659094a038c0a585208ca7117c0ac887d0ca51c16112856888cb14a422f855708ca0e144c38cc503e118e607180731075119629486f30aae117c21b862903e2074c23283dd117618e460f46ff909242fa37bcc1f0a3d1bce379844b0dee1ad437dc0e300e7132403946f78de61bc47b488a508951bce29486f10ad20e540f8816f01c6229431f82c31ed2369c7a746f186fa2da4294420d83ca18ec10646ef9efa2fc480646e9814e0342373caf5038e1d6a215c80100d2369c2f1819b11750f1e3d1862108561b9c0418da5053e1ab417586770ce6220429c83c7070910ae37384a50cee1ab417585ad0f4610aa373cda50ff623147d146e598ce15a236ec4c517711a5e34b80ef13051b6e45a88b9058e19a43358bb723d91b462958668839f10040e783548d9b30ac2ab44978ae20ac488183110fe606ac24b46c38aea1f0a360c7b50f66206c28b44f189e22e0a358c4010b3e3e14166801902d60f5234fc1650d1639ac0b6468b8a4a1f0211dc8210476267a343c1210c421d7233dc6211a150a3e2cf84812136040433481bd051d197e1459193059a19945de46338a560b32316cf850e4a1f04295852509020b3400c90e102cd0a0e40a82828b3f20b42cf43cf879e1f0230fc7c105ea0f3e2408068851f006414783ce8be303f407d85a88b97229c1c8439d873a1a1a069c1df0d52034a0d0c9631b65034e0b28e4b0342034c29281008b4b000c041459f8a561f022c2c1650cd5158e295869b0cd1156624086688aab04dc087454982ca04022a0c0b3111514462bc888a824304842a044d989a204da1e3c6d9078d12ce09f897a895f19dc334442f82da19aa090c0010b961f2c09084d88857188443a4429a09a020a1e3c5ad06c218b21a2c5ad0a7218b41f3808305af052c1ec41b580ce018c35d412182420bac0378529000211cc29c85cb02b219dc3ea87d7209a3f8c04182e308660c74319412188560002037c429036a1f2c00088d100de22f42e5406f836a0f1c00088d1024211cc2e586771b4a0c4421781e50e4e07c416b84af091e0dcc1cf856905c6032c0ac8217068a0c740378082895f0774414819f0e7a111404185551fc60b8a217c0010b96369418886770b5a048433981b5078e23442498cbd092e042c17183a50b3e07c439880cb0c12174a158c5710d2a01a20dac001085e06d41e3800111a2172c5fc85a5196506d61e3800111a21f2c158859f09661cbc2e591e7036a12145fc8c33095e497c2c2856289670004217c5590b950ac6158842985d60004214842b8d5a172a214c2eb00020f1c8de42b185620b8c20b85ca85630e141e380010852020c8f381f1056219cc6804429865e0f74090810b078e000446883b9063a10bc21581f103ca0e948068f670622006421481091bf20712217c3dd11a22fe42d286b10e5e07940f8842b8dfe15a21e3c00111a204843e585cb0856234445e8da50e361c5c1e383110b16042c249442b97f21ac445a42b18f96187c2e541fb91a21a740ee8a5882af167c34d872e8243150409080750722413400041218242172a0aad2a10ad1046e259811a824310bc000854111a21294041851105d6117c23985390f9616e42d6843d024207c40f282b10c6614dc2a5854903f610641b981550f5621d20aac43d0b5a14e41e4815702aa3e2453085d70ba20d7c0ae83610be210aa090c08308be10bc000843d0f96150446885b9094a144417584730a72048431982b185623faa090c7cb000210bc2a0808308be10f428882eb11a216e42d684a50a9615242b483830bae1744090835e8c6716b47c488750e8a1eac16c83c8885f150431982e3010610bc32ac003072110be00087cb118a10bc33b88b4885f144417585ad010618cc1718e9f010614a431982e307be117c21784a508e61eac1e046338002172c7f185408adf15a42f785288a2300043e585cb203e1502276c5571a4614a223fc3b706a10006000815888ab11cc22b819e83a315a422f828d046a07421facd9d0709074622f852906fa0d7208ac235246d03fe136900a819b0f741fa88bb0721030e35481d080670e143178fc880571424334402790e631b2000c7cb0b96150408a80830002231c6ee400189da21cc08a800108e6172c3eb87d50e6e155c29c85290c6600cc18d831f064200ac19c8335019a032c01383ad08c6) (ReplayFast.packedGroup 6 0xcbc40587cd195a0b74794815f178220fc18189348267409c58b40d9800e18c44449287057501c603886310c0a46740a3852880e304cc43e80bd00e204840e38881215a0362038c13310fa0d9c05e918105ae17ac1dc82df0a5211cc0cf807117ee0d9426a89670c221ecc181893f1dd50b7e8c082df15ea42b487f42df881a2e1c444820b23bd0b7639b8b8685af2d0457d843504df3ca454f413388ca001c09982ba828b10346d2867719b609bc0a280d501990aee57d8af50cba34aa099c007057618c40998f0f20622a420f3c97703cd0aee0038b0d163a080e3188f0e82d3103451684cb090504d633b813505321a6433586d10a4a103c145816b003205b41e982f302d1073633b81cd04061a7434d8e2103c20064208816518910a666d28699026a19ac240816500d1080e417882d04e6080a143ceaf003109ce34e801884130ddc42141cd8cee080c71081cc840720bc416801902d6190c24087b921bd07de1cb8a9883cf043c0f341f58b5a12f478041e7808e0c2c42241e1970a0f3a0e6c677095e120429290dd00d210bc0b28e4a82cf0a4c0b341b18cee22ea0a0cb0715da04e67948a90826b1a6425740d78e0607c2066ca5d093e3aea063c31f0405025639c834c8037342c22f40118462020a003c00701ae0044041801b0461010629286dc8023001c06b8159002221f40cf88810c4a0b8c22f8c3f0ad1004600d80d70aae056400382e30a5214e41c2862f00822e74063851f0b661fbc525809508be21fc0cf8735026a004406681f10af22b8c7148df5087202aa09acb9d0ce6369c45880af8cb20a2c16b40958fde261c68581f10aea18fc710872501b5010606b801b0c5e0e140ac800705c614a41dc812108e6188402085b3149621d41908095087210ec05785150a2616a2057c2bb10361ec204ac00705c611cc1c280410b6621d419085291a16117c52581210a720ee42de887f00121ecc3d88515027e04dc4a1895f178e19343b083370666118a020c01b0c5e155c00382e30a5214e42de88a30d4600440f885790716074c020842d1c5202bc04a40d781ae21f4003850c823f2bcc08dcb311e522a5a06bc01b000e3b9204ac3f10129004631f80110bc64374070847e8083031c351800701ae437420884c90022179c7fe8a510081035e351847f02ca0f52063c6a3173a147c3f788bb00a6437204ac70d20021a5a029c4810202007634f816b1091006e00d80530036231435686370281006e00d8881003901ce0ac806d886a11cc699856880c718c48ce401d8036001c00e859d000e006c00e86ad0c6e177c262859500da038406b80ad00c621fc7428b850512108423d820880c71ab431b85df0036001c25b806310fe02f48c08889071a1b9a036c0071d2e0b7c445406395662adc26786631ca9007635686370bbe1314264859521ba018c09c80e101ae21fc039842b003a09bc2cd869b0cd21cac08d8135018e1412031c5df0992018c7fe8072803b22ec03681e680371ab400e863b003623142d3873303c2307c45a401b803a1ab4003811f0e0209cc5f780e1098a035c04a81b10036167204ac6ad0e022fbc26280d701c209cc034863b02722e1414487c70f863ba4297869910fa19ac8ad91b880370074356811f0e022fbc26280d701c20304139863b036200fc00d8094836301a486e828704de0f4c34c835b0a6219a208fc11f0362001c1718529003a18ec35686c70272030404183df01d1047e00381b105c6117c18d8385086a0a34294800f00520d741d380fb08e6372429c81590c42047c5e0887505aa07dc2fa8d61069904e65ce80110272437a0d8c0070337003c0b9c631111100763568637003a23140a0c5a718821ccc0cb81f4803b18dc00386ad003a14a422f828d03e20b8c0a0838517da3ff40b980631a4a020a0b9c00704e6003c0398d250bb1050617180bf8636345c0f8401d883e007204ac00704e6003c2c480731b0e17641a183df112a4702039d0dd08563d0c45d40639ffa01240cd840f14a2036a024ce851c96018c06d401d870e478c024878f1af9001e0038f690d6a1bec0038f6900e61bcc00e82730a2100fe0e685e2803b0b74003c2990786038c1aa8a350c7e229404a80730de6107435686a31b4e1adc35a88af0a3e087c2f2801d098a2ebc8638533007e02fc00381730c0e06c40a0453384ca223a27dc87f1ad913e632687b4878701cc379829901c6229431f83c308d6082c2f284b71d0621f486391d4883b331414c4315a18e223a14cc29909f2369c18a8881083913e614c84fb062b0a641e1831489eb04047ac866a87871ab46264299853201cc37983c288ff22e437b88ba883f21f405e91e284df0a1c137808d0d5d0a6614c83158af201cc379888a853301cc37983151fc60a620e6c277039a177a00ed0fb05161484046835b003a14bc37f441d86aa087c3134145803e3aec00e808b1bfe0232039c6f30a5201cc0a28f69012a22c437d81f1081a020c20f841d07ba32c40568556828b01cc0a286ad0c6e35a47424145828a22940f885290aae074c03980950a3e1fbc45d86730d461b2c44084f480e701cc35685570a5205146d3841d114a07c40e986a30ce61b2c23f84f58af21c3223fc881028901ce2948073086a051e239870702b101ce7f18145028e038c45280731ed1051e0a38465886a))) (q (q (ReplayFast.packedGroup 6 0x10d40128529024e1e8c28f9049029e19cc43e82eb0b5a155c365865707ce14e41b6838506f607d41f190c51bea1c342e886c91f4e0c2c6638237199621d421c822680f704a40ac8435101a205403d8129033e0b8c00382eb086a21f40cf83850b56292c43f809480f7049c0948435004a20340cf88151026201c0ac800705d6155c28f9049029e19cc2d686cb0cae13b428481f10f821f245c287f50b0206745fa8a3501ce21f41c286f100f505a65768af315ea426457b414da1024172099c79d0d521a9c86e8e04825304cc003814d02522bb20a6c133000e0534038414fa0921aa43538f691c0904ce012811e824f11940938025000e02f44438133026b2bb430b8af2826702f44448397152e34ec5484127804a001c14e8133024e04d40a6c6311a7504d659a8233166104ce579812995f6405457a4127853a2cdc30b888b10fe0c8a088c265021f18c444340ab881a22da035c00f11150096055806b010601ac01281591fc61594171409390ea0cec3b0406b804a01ac7f1850c80d70094049806a820f367c58440f18b8221d206cc32108460cec3af409d8b5a1a04829406b80d62204012809d209a001c06c810f013a413409c8e970b5a409c5568e251d3e2b6a04ec8c50cee04448268fe3000e03c45768af915ea2aa456b8aef063a0272078d04d01e23f8c74b810702663c2c731410795662ab454487931e1d03c67f18839000e2b645558433020d01ae012806b024e117c7f182e30636001c17581590126067c39a8bcb01e1049e0358473000e0bac0128621026a067c05584a502520e1422b8126826b01ac310800705d602ac1e28129894a3e02035c02500d63f8c0078d6c81271fbc41187c3118a024c1518252824f231433b81118d321b6a035c87d00d5043e5768af915ea2b5c55481038b5a053a07ed079156501ae0128fe3001e01ac6b640f1918a19dc049406b804a01ac7f1800f118a22243c082ae80d7001c06c806b001e0094055836b1b0e03c407e90271dce2c2c39b8b0681fb19c458b40f18cee169c4628839000e22e445a8c1f032e1ccc32289a7020e04a2076c16b0d3a19aa06ccfe30049032e86390da81574134012406b95da2bbc5608d0d1551011e5ba8cc8804b009444080470156032a031c5ad09ed011e01288810156056400382eb086a14a4012862b08be011c04184a510fa067c39a887505a235842d680ed099a1a6430340478156117c0ac800705d610d4294853900c6009431885eb008e16b406c80f1033e1cd47e0823b1ac230a46e5887500c208bc028831b0ae601ac36f865707ce0154251814d0aaa1d6a035c7350222040c49784bb00d503c643e802481b3203406bc87d033d02ae012817311022da2023c2990fee04d2012c6fd000e009406c85390a5210d41758159070a020c2d580ab01ae032c3188569060a210c23a887f033e1cd41698d471a7221d4023832b0965035e06c8529004a02ac1c2800705d616ac21a80830866056429c86fd0c6215a41828cef1086118c0c187cb0fc20f7409381b111761b842b38be08157036421a802500c61bf4403880d102620540cf80ab10fe032e1be8528815714a40418433070a001c17585ab02b210d429c807b0c6216742b4830508d2118c0c183dd019602ac1d08297069e28d485240cb8222079c493810f03ae2114307854280f7129422f887517be1cec39c85f0808b069c234402580c61bf400380d90a7214a421a82eb02b20e142d580fd02d20b8c01280bd033e1cd461482d31a720e241df824f00f6292c2f680cb064219140ae8939047a0c1410b804480f714a41718435000e0bac3d186fd00f502ae17583850b56171c06b407b8a720e140cf87351a72093c1698389185205c42d58a4b015617b421d832102ba24e411e8305038d009606c80fd02d20b8c003815900c61bf40e686310a520bac1c285ab149609ec06581190eca10d40fb807b012a0d642b48305042e098c1358241004a23d449e40cb870a1b6417585c703e226ac1bd80cb1dae03c44e58422812b16ac2948539051a117c1d39033045a342c07d809483ef10d4294853903ee10ec2b4830519de060c10441f78a7214a421a824f070a0bac2d581f6849f10e417e8183108208263f0812683ef07dc095412788ea0822055c12b1282049c39a85ab149621d405580c7097612b43ad853f0a3505a607e80d902b205a40314243849e04ac05a894118c505a621a852902d21f2c15940fd800e03640ac843500c620340cf81cd01fa0b8c13d863105d60e142d582e3149610d440688150a52090c21d8c8f138615a4182821719a2060c13182ab12120902121c2e3070a10d440a881305d616ac14181f78a6a07da07ec06301b20e144038435101a067c0e68e211b4a1b6400382eb0b560564294853907721bf420681691d0a1f2c0bb8631048603f44e18373052e07c207ec177081a1b642d585390772090c21d89c303e22fd406f845f172203f4105835f10e21d72121c81510260a0c088892103ce12f433e900503da175a0fbc53914963cc41218b6f0b51071e421847506f1051e4448141872e2a4209cc00700e304e45834063800e01c4232806302822bd431881f71111050631886fd02822bb44d08af915f6071c56b8cad05ba2dcc0af8bc1107e21042b3827904ea011c12c895282831bf40a0826f0b8a) (ReplayFast.packedGroup 6 0x1b44335816b003102a6000840711763a142a4852b0f7a0b34651408b9506187459b401181520044440810f000223242e381e5074a2b745d086010c1a43aa008c0a9021e182400088c90d5a004405e81e5074a220445987330afa042c325808b06e902f63188013111202e68a08646815302a405e8f2b015202f400088c924c60eac0f28adc815321f4318810f000202a42e380391e5502a631880011e56222420b8a311ce5027618e86d91d3e372404e8f4d06c21d1415080bb05b2144c3d781ff0791029e2ea854d018a0b3a00ac0011192005452a4095800219dc098407b81662aca028c5ad1c11009607d89aa802b1acc00086f511920514055401380021ab40984011800223243568a550a7616e46dc82c719062fe413b8c0e800f43d420680ab183e485c0c982048003001c0128015000201ec29482eb05c600441b6887d033e15a40ac8539042e0dfa008c2eb02b20b8c2ab8539002219d436583b907c633042d685d10976292c08680948003004c01280070cb601ec0ac8015000e01ec17585ad004a155c33a86cb065e00043d1870b06f6174c2e88ea507ce195c27684bb0152159c28c80cf122e25d2009c01500a200043f78025000e03c405380130aae0bac0ac845f0d9619d42d6811b194d004e05c8013023e0e0409a40138172004c2d6812715e62bd456083b3110e1d2c65341278b5a0e045648acb21321b2c33a908f159903c6078855705d6056422f82e30d9619d42d68d0b023715d408bcfff0cad03c600780b8814f00540008025000e0cbc078855705d60a3422f80830d9619d42d6840d0cb213b40a581f11816392c6248c1108b2068c0df81170ba6029c060837306a1045e304836d0c0e137467440a78b5a0dec2e98095014e384a078c6f1004a001c05cc11710fa366c445401580020144012800700f614a4175815901720054171827b0266020c1ef831d0866155c3d1887f033e1cd40788875029a3efc1a085b119bd005603d8051000202e4099808306b205642948839004a001c43f819f0e6a0c6400a85371102067c17585570a720db41c285ed0b56321c74e832b06521344006897d0b2e126c38881d3033e0bac2ab853906da0e142f685ab190e17e419583290a05005603d8051000202e40998025000e0bac3f78f69107619cc35484ed00d207c41d0834f002a14944d740b980f6056400382eb0a52014400087ef0f460a3422f80b905c6003c18d811b01060f7c279826d0d862e546288fbf1b5e01845ec411b80a200043f78139000201443f7801d0236049c8e58c10824f43741eb828b024e22ea08dc7ef003a43740bc8128817301ec02880010236020c05c856e82671fbc00e813302731a9c02941339d5e43741ea83d908a20a2c00c80690a561aa42a44129830619ac093c6a900d1047e56186171591046e3f7801d081a28b41ec86a90d4e47f205cc05100021fbc01288230b3e15ec34587c309023da441d86a90cc219940f0861f05120adc142845306aa006406a80b9032a071204ac5ad012902c6225888a81271bc4445401395da2db45614001804a001c03d800108e61884009809306da22040128557000e0bac33a85ad0d9614a429c80511072117c6538d0b01060b8c0308a61081a0d841f386570296145428983d902ba09b4176881d0f65024e012807b0aae001c175801302b2188402880010a5220e404986750b5a1b2c2398539033e00245f2802706f602d475285d105ce0c5c1f1870b097611840fe82710b51024e00380250aae0bac0ac887f0cea16b436585290a72117c653834b0ba6248c1f383e303d9004e03d8025000e004c0cf80090126196c058409380f6001c2398013033e024c08d82eb10e60d1a08dc87303a1024e003802500f60bac00084730c420564009819f0012024c44080b182b21c1422f40938aae14e41c2862f07ea33cc74e80b11d4a142c18b87b109a207f419e4013800e0094009808d90fa0db2009c07b000e0bac233807b004a00042398621023621f43b28159000e0bac01280511072023417183850a52155c81c8d0b0a7221d452580931d4a0c8425d82b50846031c00681b9026e1d744b8898d127a1e5c360858705fe09c400982411cf60982046c385000e0bac43a850b10fe13340128557000e0bac13380b10eca14e4028845f094a0c942068ccb0f361ed43d8826d100e41ac04691490efd046e03d8025076102562e981ed07cd01ee012800700f605a403d8025000e046c04a811e82372c1c5848785028d01ee03d8af5004a2bcc0038aed0c2e156a03dc11b0272049c43f807a824f04e408d887f1e52395c545411b804a046a04ad0c71a7501ee72b8aca80ab43d47f880c280a304a404a819f00f6001c1758435004a155c29c81270f46056405e8171026619d42d68d83004e02d402a8c291ac2175c32b8f6d00a207e42b9817b09462792099c129004a049c28f814f026505c604a80bd025205640cf807b000e0bac21a80250aae14a4093851f0d8a1b2c36a86d7029e0b8c0b880830306065c3548584832f437409380250a3e38120c1c6a70ab105c639a8433063a0f7c43a85af0b6205c461483c11eda0b541f44095825202541718159000e0bac21a85290a72060c2d68569045a21fc22f418382520254099c159004a049c28f813305c6159404140958eca01ec0948159000e)) (q (ReplayFast.packedGroup 6 0x8e00080071192008c01f856905c605640378576807f0124011c001000e1bd4011801102b20b8c008806c8047000400386f5004500960d584928047008c0ac847305d60b8c2b4800700020f1c01f838f004900fe23985690002001c1e38429042e0c7468f80259efa07c2011c1310046009454c8a9d15122a4439b8746804b008c003802515662cfc583803f209a2b82028c2cd00320774248403f800e10f43a18b3d007e1914028403f800e00d453e8d8d0f02169c051843f162d0096003904d000e008c0128359001e361c01f8b0b0b5a277c3048051027500fe1ac8d870bb61d0c01f8b0880a300040f288c91efa169c3cd83cb1b4a129c7dd403f9d9a21f40284025800e00fc8268024807f2c2c55b8bd5150100961ac8d87006a001c39b85db0e863b9c5848b010b4e1e6c21f4023800e000401181e5004a00fc5454025800e000401181e5004a00fc5654025800e4134003800100460794012803f159d009600380010046079402a837300490156003800103ca277c02a803f158501562ed860d1b0e264c026c3a5009d00fe1d2802588323df2011c007004a2a6454e8a910e6e16b443a904d0045009605c8025167e2c2c54087931a210096003904d004a29d45368a7d020629c2012c007209a02e401289cd15662c1c57085ad0c360c5443e809d162d009605c8035000e1e4c4ef86090b8e186c43e840516121cdc3af84b7125a3e1a003c001004a001c5ff8011009a00fc0f8404d8002105c518403f804a001c000803f17fe004404c808300aa117c1f5843d0ad212941c18ba5078900fe01280070002105c02a804d02621a8c00884350c62307422f812108e605643108a3103e201ac2b486a3010600fc6038625070901ae405875d0416242c23c80ff0f65013602684730c42056409085570ad2015422f80070002009420b806b086a18c49158a310eba07c4128899d078a18f2035c00117fe001a031c78701ad0136003804980022ffc008400780920bac02a8159000e018c252806b1b06067c43e862f06da0154012804905d6001c00081d900d60fac039804d075619cc2e980c118a501ce22f81f110fa33c41c2406b8002076431884350ad2117c43785ab070a21f40cf880d1a29018e00380250002018c0a780a901e222bc06186a9075625bc10f80d518a5018e01280490002001c17585570cea16b403180c10ba6184c026841512de2e1435c913301a9018e00086cb05d619d482881ce800f012431084730242056417585570ad2015422f8539004a001c21a86310052018c03584a51e82057c2c885930eba3e24030820f067901ae3188001082e1d74105896f069e0d5424f8c0b08f2366406680aa80c70124003843505d6155c2b48001004a105c33a86cb24563cdc18084bd1cce0d12003c04905d601540128131000e018a024c00100aa00940248011000e139c098806b15322a745458a91151a1cdc69f406b9ff601fa024c0390c25001e00084e7118e001a012c06b00e616f4171805508be15a40008159013607647658631025216741c2862f080e033c2d98d0b018a1f2c5c287f7115e0094304857901b6012407081df1b8e451c0a140258c5e0e142ab8539004903160678001080e22ec3398da7067e464a012c7390e76009415280c4813701ac171856902b201cc239806f823601ba039c09b06da01ac000807303b204a204dc06b02b20bac17185570ad2015422f800100e607640948435070a18bc2ce84b903e2026c069810d024d026e2d5831b0cea330409a8df280e701ac17582e300aa117c31080730e8e04c2037cd33086901ae008800117fe00440988055001e01bc035861701172c1c7918a9080d70154035406f80220004463805516622b245588b050636176c59a87ef1bba026a02ac001011601bc1cf8054819309947de4055819200044638055212a064412685610d7103260008417118e28c473b80c880df2204037409ba4de408c74d406f8002022c463806f088a026a037c06f04ca08c45708aa7151a02cc4ef406f85c60564045800103b201bc2b4887f021d046e5ff8000821f319c0cf408b802205643188001021e097c10586870022043c000825f041620440ac8631086a21fc0cf880d09d61cd40608001082e15a42f58e511a8e0b4c69c811b1462022c2bc81f1028f04944d5411b8bd60db41758bcf196a3382087c011021e04a41c2410f80220b8c0ac8569086a043c6998472821f00442ce811b000225740a58557021e0bac33a8c26821f000420384451b8e43ec087863f01b505167e481f082733a7c0414135802214e433a885110e904ce0ee844d092904c600088c70b721fec60f80c318b904a6440801108be05642b4843510fa049e7e0819e822318dc283410f821e000206aca3501aa088403387c70d721492045c001082e03943518e848023022c00888810221047e7858a9682370004222895d21f6328c148809702d6059400c8b8500d21f042c58182821f25747fe800112ba11142038dc721f6369c74285e7098a0582045c001011600e40cd410d970a00042c7859f0d4e197c03440d38002101c06940bd8c0602f2045c011021a2d0454f808b19750436739863100220434238888e821b39cc5b940f18002101c0a780a90d521a9c034828b21f60f6423c8b62819f1a8c05440c5842e3dbc2a38db2817b) (ReplayFast.packedGroup 6 0x2baa07fc0010aae0b8c1c885390eca03fc09084730012000c093c8330e6a42346fe811f81d6251c08dcc911dd61eca07fc0010aae0b8c1c885bd022203fc6ea800107221f9c3f485570cf20ee429c8dfd020f22ac077892501ba258439a81071bd221d425f86d30571041e0d68339066e193483a40ff820e0074166852d01fd044600082e30b4a0e42087c7e90919043600e81070c66040207ec8d101f9041e029801d1d550416029801d2259014e35087f100a5040e00e83d518920b3430180ff8a56190207ec56d0d32411a070c8d101c103c604784a1126e3a1a070c04d21461aac3f9831101c206ac5b0884881c3169c0c2804c8147479c7be86ef2146042c3f98311022501ce0398d6c809318dc3cd85a70092028c85182c7058221ac41481dd0a1d033e10b8db280e701cc3058888815315b4395818d0cd501ce00080a900e6033c5a28b4115ea2dfc0008b4501c20ed406c40e18002034c5a240cf82e602a406780db90fa3a0a06cc7cb00ea0356411879b0f8638cc43282e10625033e03980a701a622243c980ce81a71f2c03a803f90461f0c3cd85a7007e219c0ba8f06819b14943e4401b8f96006c03a40a990fa02a2062c2110e9a02ae19b83a910e902a6741800d015215b4024817281530004039800d01522d1405580c516fe2bd2062c00116822d140628dd51661031600080c5168902ae0008b41168a273400687cb00ea1e8c444878110fa3a0c05185a715ea0334055854b18ed03362368af515320a7c109831319123e1457040ab861a15fa054c073001a02a405588890c621e4c06680c5019f2dfc54740cd9baa2a5a062cd3d0091030e468923f0dd502ae00083f2815301cc44487930e9221f454985b31a1621fc54540a78002192444440a391a21e6c02485a71f76428a04ec79b0b4e044201bc7b30f623bac28a8037194901ce0398ab2811b234401f40739e462a22035c18b0eba476c15681ba80931e6c31b8f7d226e00d441482fb1b6a0c3c00c403f8b4e20f2006c001001a00fc2f0806d001a18c4000803f02b20e4400684350fba0bac1718539114e01242e48f6f0ad1012670c87dd114e0eec172806b0be6029a01fc049007d015614188408093012400680b302e50126000800d0cc6221c306846f155900360398049033e003402a800f05d60564440808c813707c41c785688133000432a40958d12153a046c0010722155c29c807b83aa0e12039c05500db21fc007405580920b8c00682eb00aa0db404a815910fa067c2b48735042e09a202ac00100aa067c1c8855705c605642b487350d1227a410b878714ca21cc18f83210776108c2e8405585c6056443f845f10fa000418d83910aae1a246508384809301b402a806d00f6003403680b31562185c024406d801a01b4583888b011a041a036c00d00da3d24598406d801a39c44458617023d006e411862c801b01b400d82e304f601cc036801b05d60b8c0ac800d0ad20dcc0cf8735071e07c402785ec80e701b400d82e304f6006c171806d001e0bac0068001063a020c22288d1066a0ccc43985a706e60e442b4838f03e23d7c8f381e509ae0664248807321c212dc2a9809920ce13ba04cc24b0e32070425a8104812b0c6c440845e80ff067c31a815880db01fc00d800d00da05640cf873505d602542df8874812b003400d8159033e0b8c621856880ff006c006819f02b201b431a82e300fe00040cf809505d617241c88bcf066e22b204ac001063e0c8417585cd07221fa43ac842307fa0d2203fc2e3033e1cd429a875e80e73d6c7be406d801a006c0cf82eb05c60564036800f00e60ba46c14073833e18d403940118ec200442e9407380020ccc190831f0e6a0bac1c8875f00e6108c3f482f880e700041dd839080db006c006819f02b20bac31a819f02b201b400082e3072201cc00083910e6a43cc17183bb0a72360c2d885af01ba3c7c09f40738fd201be1fd82191a2501b60008159033e1cd41c882e310e601ae78f8875179a0eec06c401b80362c1c0068b091b3e01560598aaa803b0594703801c80370034863801b01662222026c62b0b4e356c39987230dd5006e00680fd1dc23cac07e801b009a467200dca6d0c3603f4443400d90fa0032009c00108be01ac1c8400d80aa0bac171815900260e142d5800d10fe003c22f867b0002117c1c8856900362ff432e401b800215a441185a70f360e444688f7d002a36d45f38863061e1aec2c081931422020c725824921860b3482d400d803601541718159002621fc2b4800108be0e1417583910a720034035cbfd0a510036000831b0f36208c3d188d11efa479c00a8be70ce61b1466086bb02ee3e0439d8739001a05fc4ba89250b56000c115847d19c1006e02a862105d60b8c1c285ab10fe006a02ac055007f00fc555405580aa01ac43e860d055101ae2a0805580aa183471b40559566012665d8a88807f2c1c7858a90804719a4292842e802721f443f800f0026056417182eb03e2117c38a8568802b2344411879b0b4e36d45f38e33061e01a415881e31c2e055c139401390fe003c26040118d26108a003c16b03f63c841584001800e008c00980110002001c464802312ae0254310801505d616b427b80070046004401f80011192255c3188621024205646b5825e807f001c7f180228023001c0118fe30021)))) (q (q (ReplayFast.packedGroup 6 0x16da05cc0030c6e35a4703803e80e3069c33f80708093000c6b680a309f600e44688049015502ce3cd8829137636d40c2830f062201a400c855f0b3102ae30a888a8147036c6b640a187de22b204dc00311a20e7c03281e30d2a28e40ab810a80e7000c93d806d0b4e18dc0568959188241c4427818c80db000c31b814880bf003c091818700bd011e295858c801f0cbc00140058d061a1404782d90009000e001800f10fe011a012c4031c05001649b91cc8007009400184350c160012023c00303160096039806d0006065c059804700062d240128ab880ff03b42b18018804b02cc717400da13a020a001c00300da000c05082e301360284171800304f601fc46880a105c605d4001800f001a00942d240a18142000c74b80ab15660034001807f02d2003c7be80a30ce642c2051c8d1014501fe05c807f033e0e14171800304f6056439a800d0aae0b8c0ba8003001e191c1188787010602fc02d823e817f1cd408286790b6622ac198887480ff02e40558ab504ca01fc44340b98006220400740ab8166000a050c0b90005025e46891e703ca149c375408183ba23442d386ed1af101fe3c68a888057229c3d886730055018e35280688063059435284f480271a9435080688007004c039806305c6003403f887f02ea14a4001808308be00c4055407f80c60034037c8d10091004e039807f000b01cc171815902ea00142948013012d00c60ba907d0182208c17a887d222a02fc1c24013802601cc0ba815905c6001429480630ad23aa43e5803f0241004e03980050a520b8c0ac81750a72067c39a8013070a01bc22f828d063600c42da8d3907fd01be03980050a7205d40ac82e30a5217a4001808100260e140cf87350106018c00685bd00de16cc2b48ea91ca227a43f388ab0d0a043c06e891110ea33fc69c832101a2148c095409185ea12aa037c56d00dd0206039817500c61bf417181590a7200342de80a080df03b400e8563050d004e039819f02b20b8c002883900c60034440852902ea14e422f828d00260c6c11d8a4100623f5411c821900de0ae44a683091c1901be311856d0745009622281e5041a0e94048400580e6018c37e82e302b205d429c800d0b7a0284039808100c60b8c0ac81750a7200342de8005086a062c3ee806f004a02642b482171a260ff40df868300ae068204cc56d01da158c6498019059a362a012c07302ea05641718081000a026421a400580c60034468804900e60564171819f0dca01cc0ac819f0e6a0e1403182e302ea00343e587e90fce03142d980cf10ea05d429c831b08be11140128005018e0c3406e402591a2428c18884030049001624c88d10c6e411c2d38005226e3df472f81e3109200d4336829a819f16cc39a813905c50316039817500c60b8c006856d021a1692040c07300c61bf4171815902ea14e400685bd0102028620d8472810301cc04080fe8133455c0414081801a018c03982e301320384041406380e60564031852905c605d40408097970210d2040c08100c605dc03981750bd2056400680cf107205d42f485290aae0b8c29c85bd033e1e1c5e6908d1bfa22a404b80ef0eae252c4898341069202841908c248103018c0bb807302ea17a4294855705c6056429c8081070a03140cf80cf81b222a2062c7351a72025c1d6812b10420b6c4cf408180c601cc2ab807302ea14a41718159001a044404080ab82422dfa040c1750bd214a417185390b7a2f348468dfd18ee03bc3398679122602f400e8eaf08be0a340748e290dd1018e04080630c61025e5e6908d1bfa02ea031c08100e6018c1c2862f0aae0b8c0ac81750a7200342de807f024e020c08b81b508e6188400b8bcd211a37f41ee8057011e258c0628761012e117c18d8dc9097d025e00685bd088a0f4c13684f8810301cc2ab82e302b205d400680ab086a062c08880d70aae05d421a89850fba117429c85bd179a42346fe88a9114e375404780bb00ae0f74339890912c6025c22f831b019e252c04088411bca0c1a040c81505060204221835c812f11148938dc707a605ac04b816d0522324c334801903063992055c07300c60e14317855702b200340838127010605641718175001a0e1408b81b508e620cc3108539002e42346fe808f21160844055411782ea1f2c090801b104619e42d98116824f0264171410785c605d429c819f02220ee408381b508e6002409341b5914e3754339810c820f05d43f387e90fa604841dc87350a7237f40478937020e117c18d823b050221d410083a8820f37f43f387e9077216f40828679020d018e039806301ff21f40c540d788e6188441987dd0eba0bbc72a406380e6056406b80630ad101e603c81cb08c21c3a06bc073001a056407f80d6800300040da41bf8002172a0ddc0010d7906e600086ba805b000401641b78002286a00bc001002d016e000805a836300041f041ab800218620d3c0012059068e0009240833b0004333419b800206da0cbc00111e50656000927c8327000462c4191800219420c6c001084d062e00085e0830b00047c541838002131a0bfc00113c105ee00083f682ef00041da417580020e420b8c00115fd05a60008abc82c30004543415d80022c420a7c001169905360008b2082870004401413f8002201209dc001168904d600087fc8263000455141298002) (q (ReplayFast.packedGroup 6 0x8605e803900421854058802f004305cc3188039006a02f43c0802101b6063c1db887d031218dc2d3809d1bc613240a0813b01de039404280a10159063e43f80bc831300e406d844b1d05036e0b98631007202f4037887f1ce6036a017c039017a1854017845a830f31241ea8c110cd50606060811282cb05041ea83d302ca47f2017c021019200e4244818e803b00bc065801c82f300fc001807f1d8e0ac408b82cc803b00740bc802e803f04c400f40078892001a0b5c16b0f36430c4fc824509be05b2048c2f5034a1c94166818101ca02420b9c0392336008401c80c524c5059e06281c282b7043c09540bd8072059c2258d6c80a7014c00e814107b20f5451a815b06d204a2031c053003a050462483d9017a0a2c0314167807200840628e731ad903a606481870892059a062c0c9236a28d40c4403f888e0a440c84039807200fc31840398366031401c81731e1e03a20b9c173007206c20d9c03921b506c68698888818b031405f802082e7220401c8b69007e05ca001c6b10005069e24b8002834b13c400141a38c52000a0d0c48b000505260a4800283030604001419d8366000a0cdc3db0005065e1118002832712c40014191a016000a0c7d06f000506360c78002807700ec001400f801e0cb20c4d1a70005061e2d08002830b22940014085810a000a0c1cd69000505fe261800282e3336c001416f8a42000a0b4ccc50005058e70a800282c3003c178405d80ba000a0aeccd90005039e073800282b716dc0014157a352000a0a7d103000505367e88002828728c40014141a0c6000a09ecf8d000504ee83280028273003c47e41339cee000a098c39f00050396072800281c7038c00140df81be000a094c34f0005049e007821a82270d54001410386ae000a077c3510005032e20480028193100400140a1843e000a049c3a10005022e1d58002805f0ac4017403f807200fc09d80ef0141021e001856d24f500fe0628093020600fc01c80c9010e034c453408796d219fc045403f8072040c065800301c600e4062810d2146336c01f8075010d043693d800282070314010887f017e22048638039110e04346b640e98226222205fc00302de2294161840b017d024e07481030072024a017c02f0005040e7e380e981d200e45b48021014e032c43e88890206183486a41039e7e2a42017c01d005d03a601080a70072220408684fa818b00e40628b6901b6032601c80ca814f000c071863f198a179435286a1098a01a4073821f02da1482017c10100fe120401740398006008401c888110fe088c064405b8006100408140218042029c5b4805b10fe03a2089c14115d903a607781b1072e058a062c87f01d1029e053805b004218c408980c50c2a221a089c003022600e208bc82d0a5627c2089c87f0006029c02d8113034a066a089c2030325029e01080a71ce6016c43f80c5818a33e41cd8162814f000c31f8e3080b7016c0538b690041029e001805b014e0082088c00303ca28e40348a0501be056a02dc87f0042016c5b4805b004203a42258881020e3ef4086d0d30c1a050432e41078006038c452816f05864452077c171072e04c2074c8810191028e4248e0710d1016e02d8021014603160b0839b026102ae06286e1174e02aa062c7350bee134c26880ab90ea1d6c3d8832b06520e72051c05b025200841b980030232053c0bf803902761cd405184b1034a479c7be80cf02ba05340c881a30d8a19cc35f800f10ea400c1f3832b06520e62051c003218e00e444080a280b7000c01080a70042016c01a80ab018a0dcc074801f80060f6c31b801f21461aac2098a39235241bc085821f0bba3c34042401f80062344823806d003e397c3369103237641ba02dc0ef00b60312082cf7d03ca234462a8f6702663f6400c85810225016e7be86730042229c001867311a20dcc0f287cb00b603fc2a98d03092211344248f350f8903fe00184b1220628e40dc810b01be3ba451a835681df000c01080a700420dcc06280cf01560344074c5c71f79035e00180cf013623441878311018e0ac40348a5903f6121400c851d16c6190a068c0030ada18dc03685df0bc613248dd40cf80060f6c46881e51ece031c39785710562440c1888188818f1a6c13940c58156032205cc0031c0e12044d7827706a502ae00180211102029e01c8e72804f21d41de80268147067444340218042029a050cf23026101c634280a08093000c02487c30d1628d490980e5027a0212033c4150005012603386a1051d00860b98049004235b4038887d0f96222c32e909d018901c66b68021015635b40518049007e008427d85a70f3621f4322807100ea222c69e80b880e301c41b740b99ada19741c980b90e56076c414886705ee3a24062cfdf15b102e634e882910ce0bdc74484408043000c27d8049014635b405c8021030a031401a83b7013a13246188142818b000c05f82c5058e11aa05fc00321461bec03440219ada028c02484fb017201d42d3879b010e00d404e8021099202fc3bc8866817f000c05f84e50005021e2d3879b018a219c41480871a7a000c036821f1b9e11aa043c00303b618dc85186fb0e5601a40de8dcf010d031600180e3249e4452054c0030b4e1e6c31b856d1ad201b493d85df015a087c1db80a9099216dc830869d057e275205fc2bf057a) (ReplayFast.packedGroup 6 0x56439a803b03e200ac2b4878713d239441ca802705d616b433f90f300a2019c21b823500b602ec09580f306c5019e01c802f0e6a1e1c2d6867f00a243cc72889e900b602ec04780dd0256247c4b686df10ea0f9c0d680b50272002c6c0851880a3207c2b9876a804f00840ac819f0ad2009c00f888108be0894403800905ea0142032c54f005d018e342864f10ea29841938f830941016e918802e80a3188c85181830bbe381c034855120ce0522015c0210056009e010802f007200ec0f880010a5205640cf88390aae15a44f48e51004e19e4365888108be49dc455887307f2022432b404f804200bc004812108e6067c0ac87350a9e00bc01c868f0d1a047a026c2eb005a025201dc021005e007c0008529033e056401d85690f0e27a4728804d05d6013c440845f044a201c004881f005e00e439a90f300a21b7c0958cd5017501462a2802e809f008401d802b803e067c0ac873500550136010856902b2067c07181a311024454355845f019605c40738225146a120c004402b804200bc34c801d08e60484004802a807700bc010801f000214a40ac8557004e19e402e802d01c6068c0a6855d028206ec84480e6804f00bc0108557003e00042948159004e0bac016868900b9009e0108569033e2204031845f0012089200fc021005e00e40008529033e056439a80830ad21e1c4f48e51009a07c40278385003e427460287e70d0a10c405d8d390255007e010804f009a00d42b48027000214a4041801f02b200ec175856d0ac6169c31b90710306381c620885f00e5013e0108569000214a404188810bdd0136010802f0ad2009c04180010a5205640268881020e0bac4df803b804214a404181ab004200bc01c819f0f0e1cd487983851ca227a434980bb00761b8c370812a807700e40178021033e1e1c39a90f313d21a4c047896d070a16ac00f87a3007617242f68fdb1a720cac097851b1e050136010856e807700bc0108039070a067c39a909d180a1fa43f386930bda023c285832b06521362013c021005e00042948083003e155c0168569004e3a340f84027805e00840418c050ce605a200fc021005e048484e4001804205640cf805b004e234402785690f0e007c026800108e6019c03d400180420e1436c82eb11a2019c22f8145007e169c06488d101163d7c8f380510002162c2c18e6900ca00ea033c0c9026211140cb91b5224e123c2488a35093e0682026c05b003e009c0278021033e05642b487870192025c01a80670c5602042d380c911a200fc061804d00321cc400084e103c601a42ae8f86803f009c0278071003e070a038c021033e05642b4878701c2019e440807b08e5013e010802700b6067c0ac87350106019c17585ad0ad2013c038809100f213da048c021070a1b640cf81590f0e0bac2d681f10b8e1afc04885f709a639444d58d4702490246010819f070a1b640ac86bf0e6a207c41085ed0652051a03cc1310b4e23447af810523ce000403c4071804200bc0cf81590f0e0bac239812108aa0cac19489e91a1e01c42114079826201e44248825109a0424226811106e2154c10387c680f304c446880791c0e06642c080df0216040c2c181ea80f304c407f85530f81013e01085690106009c0cf888108be10f411a804f1829019e010802700b6067c0ac873500ce0e142d984f7003f064c01a801e80cf0084013819303e2020c0cf888108be12940aa4027805e00e4010805b08ba05640cf85570cf21b2c02e80270772019c1758c2b211a048c3f4816102fa0f9a033c0210aae056439a80c508be15a43c38d15100e02442b5802e804f008402d819f00ce008401782eb0b5a020c2ab867902b21cd401388aa80cf0084041805b033e20e42b4807908be129424392a10b6607c41c2814d0346019c2ae81ba80f3008401785690aae067c03c81f1043a061203cc021005e00e40ac878701061b2c33c87350136375445587e90fce0fbc06e8e511a8e1dac15c857300f1026e010802f01061b2c33c881f104201e46ea802e80f30084017803902b21fa43f38eb700f2056a02ec021005e3604239405b8042067c0ac805b00ba026c00e8473079a03240989127019e127c077409b80420174175805b033e056439a80830136117c25285690bda00840cf8235087a0d74027c3730706013c0f8409b80720084041805d05d6016c0cf81590e6a04c4067809b08e6048400485690f0e22041c285c70b5602aa04dc1310336026c46881a703f6035c051405d8042016c0ac819f00ba00742398569018a1e1c03dcd3508bd0176010805b01fa0e140c981f1033e034422f84a5022a15a202dc039004200bc0ac819f0aae017403d82eb0d1207541c2805b0a9d01ee010805d02b2067c062845f0ad21e1c03d8d3508e501ee031816680bb008401780390aae067c0ac87350106017422f84a500f60bac2b48787046a075443a8d150ede16bc058881f12c902c6010802f02b24234050c021005e00e40ac8ead013e023a03dc02100ba129422f808302b2067c2b48787046a4a840f88163070a121c7a985f51859017601780390042155c0cf815900ba0bac440807a80bb00840cf802102b215a43c381310266027402e84731c0e02840a7815700d228d41888ee90339028635080b880bb0174017409d828605a4350814e8073008429c402f82ea))) (q (q (ReplayFast.packedGroup 6 0x1b32001c007000a00bc010800f02b21f742b4887d10fe0104053838508be07c41c180030a52002414683b7130e3c44149855707ba3e643e180b702fd000e0038001001e0264064803f000603a40bd81b7192600640f48e35022e14ac24981950f920f44080400f800200840178039000a003c175808302b21f7431885690f46006c1c285ab052a005422f84a5087a21d439c873b1c320284756809f126e04dc05d827f01f60f247a9835f02a2095c02a401d85d605643ee86cc801f00140008021005e00e4007808302b21f7431885690f46005422f84a5087a0a5400d8385037e3b9c45486850d061ce439d83ed011e0b6449b8eb8803721f4003401590fe001a009c021000a00bc7968158801f00840178083001e07c404e81691c8a14a2007c007004221f41c2887f08be301c2b44009800e0104042816d004e05bc0094007800200840c540058002008421a4001804200bc0028001001e002400382eb01a6420a008c8710eb5003e0178021001214a400280070aae00b40908dd480130084017800500120bac841800680130084000812110461f2c22e808d004200bc01c800902b21f9c3f4800505d6001c000855710fa0e141b6800f0772017a006d08305d5001e0108039003e0e1400681f10012117c07b80071b5614a400280010c2a0bac2d58703002a056400d902501060074239862110ea0c9c1928011059204dc3d884a30bf5006e01780150002001c0694011805e00e47c18cd5007a023a006c02f0042001400f8119002a1bf4003852902b200042b480d300121bc400684730c42006c0188065004200bc378845f0ad2169c000879b000a0bac1c285ab0dfa14a433986910d2600ac2e780ed096e12ec27e84e309be00cc0308a611f060042019c20b025e09140524031804200bc17580310b92229a018c021005e18840ac854f00570084017828d08be14a417586930eb61d8412a821504ba013c494804506c5006e010802f093a020a006c021005e14a400e800c802b00bc0108557000a001c0268528800f0084015800505d6007c1c285ab0036002400080150c4200d4059800709ed00ae00d808b0b4e479c7be84d7018d006e010800505d6002422f8159003607c400f8032803700840178001000a0bac2ab8689011621f41c2836d19c2030400780c901dd003e010802f0b561a24252874e800b00e40178021000a07c40ac80010eca006c294800f0012117c6d5828d005607bc00f83850db216cc07b879b1a2e0d8c2ff832704521334665877f100e208c5df84728057008401c801b0012117c0078529000a07c40008765003e0e1436c85b301ee26ac30481491a2e17fc3398327064a1c7a007c01b001e000443f80a8804f009c0b68186804f373c017401b804e003a00bc02f211604b41058180801f008400281f10002155c004845f001e14a44c383c4801f0084004845f0aae00140f8801f070a2674010802f007200040078557003606d4239845d0772056484688a7002e19cc3478161053e00ac03480e50062179a015c0010f36001401a80c90992168c2cc8501059a1df41ea83d3146a05aa013c06f0001003e0108569010600140f8800908be0e0c00f90250709002643f8000800b00840178039001214a40ac8569001e021c00283b9017e117c378801f070a43447c1804b128e009c23981210c42153c77386850d060c9c06e808f01e200dc03b82c8804f001400780011046016a00fc87d00010016010802f0072003c04380090a52056404183e5003e129401383851dce301484e87370e721cec3f48004804f00bc72281a2803f041c007c02f00420024000855702ee003c33c88a70f960354090400f814e00840178083001205dc294800101b24272004c021005e064c2ab8001001219e46ea88ab0a9e1f2c1ee882300860632004c02f02ba002445483dd0285002601080010f9604844118048800300840178039033e056439a80010a52009c1c2802b0b661b6400482eb0cfe01743d185690f0e27a472890f300a2420c66a83e70cae043c02b812b12ea06a428c84d10bfd0026010802f0072009c1c2802b0b66007c1dc80010a52067c0ac87350b7a003c2398121001201745f286850d063e0c02587b30f62015c499894703fa14544b1811b097e1e1c0938760801f00e401083850db216cc1dc852902b21cd43d185690f0e394401d8053044a117c43a8d4705a61dac69c800f048602fc0a980f90876194c0f840538042056401d83850db216cc294880700b6014c33990a3019602ba02dc10d05ea428a01dc021005e056429485691ca20e142ab8679007615e402d8d030279016e010803906e6024c22f828d09b5014e0178f83100e207c410805b00a6229a02dc02f00721a1434180530176008401781f1070a1b642d9812b0876072407a8703115206bc30483dd0296392c0a440538f961c94036403b805e16cc74e86790db2375401780390fd213a2015c021005e007c1dc80010a52067c0ac873500560bac01d8473024200242b4878713d243cc02e802f00721a4c08f404f805e00e43488693017500ee010801d005900ae01780210072007c013838507720004294819f02b21cd42de80a703e215a4029878713d239441ca847302420024027802b075e01ac02e402b8236251c5ed807c804f00840178039003e0ee40008529033e) (ReplayFast.packedGroup 4 0x1d842e184be800f000c0108001005e0024007862102b2117400382eb0ad218c4879875d042a00840068003000200bc01c81591b0247cc3498160800f001c00080210012000c00780830192188409a8159002a117c0ae81f110fa0e1407b85690c620e0c3ae820b0022001c2b680ed0192044c07281290c6e02b4036811d048a1cb4063859b08ed0046000800300420014004800d03e200a42bc884104b6005a007c003005e00e4004800500420034000862102b200a43e788a702be12a429e91f3013e0fbc02b89750a2e159c318883e801b000c01084728013000c03a802e80070014010802f02b21f74001800d0072001401780210006004c0ac85690012091c2944009800200bc0028021000e000c007887d070a004c2ab863702b21f74318856902ba03140f8803508be0e0c004842d059a138c2cd84ff096e00445d24009819218dc0128dc7054d000e0108005001e15a400180090a52006400d842d003a1bc478883dd003e031c212828b05260ac4011401f800e20bc00380011f0a0a4462480cd0f9205b42408059027d00760108007089e17f406384e3105a166c023401b80020084002802f0ad20c1431881590036201c6dd401b82ca15c43ff829100fd00660178021000a000c00e4009800e0084002802f05d6003c0ac87dd02f2)) (q (ReplayFast.packedGroup 2 0x18c422e862102b236048f986850d060584156875c801700040108003001200bc00680050c42056400380290f9e229c327815e800f00840018001005e00e40068009000a005422f802902b218840078083000e14a4453815f0a7a3e0c8f98bc107ba0fe413680eb00ae10944a38963059609f40058a6103e6) (ReplayFast.packedGroup 1 0x18021001200140178039001a001c00a845f02b218840008529114e018c0af400180060004017803900420024006800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473764 : (runProg 6 (evenMask 217) (s2473764,get4 s2473764 0) p2473764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h58 h59 h61 h63 h64 h84 h100 h114 h122 h123 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473764 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2802 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3954,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1508,(R u123 Z2202 123)⟩,⟨⟨(R u71 Z302 71),(R u123 (R u121 Z3041 121) 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z4027,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1624,Z2336⟩,⟨⟨Z496,Z3380,Z496,Z496⟩,⟨Z1176,Z4113,Z1176,Z1176⟩,(R u100 Z1848 100),Z2437⟩,⟨⟨(R u6 Z644 6),Z3730,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,(R u71 Z1997 71),Z2647⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2824 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z894 u84 84) u114 114),Z3972,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,Z1528,(R Z2249 u36 36)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3104 u122 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4045 u84 84),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨Z531,Z3443,Z531,Z531⟩,⟨(R u57 Z1226 57),Z4130,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2470⟩,⟨⟨Z682,Z3901,Z682,Z682⟩,Z1404,(R u100 Z2048 100),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3990,Z924,Z924⟩,(R u63 Z1550 63),Z2265⟩,⟨⟨Z421,Z3302,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4064,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1716 u36 36),Z2380⟩,⟨⟨Z575,Z3519,Z575,Z575⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4149 u114 114),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3919,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),Z2121,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2904,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),Z4008,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1601,Z2304⟩,⟨⟨Z460,Z3319,Z460,Z460⟩,⟨(R u71 Z1139 71),(R Z4083 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1777 100),(R u63 Z2399 63)⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1951 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z778,Z3935,Z778,Z778⟩,Z1483,(R Z2165 u105 105),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2807,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3960,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1512,Z2223⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,(R Z4032 u84 84),Z1037,Z1037⟩,Z1629,Z2341⟩,⟨⟨Z506,Z3388,Z506,Z506⟩,⟨Z1186,Z4117,Z1186,Z1186⟩,Z1852,Z2450⟩,⟨⟨(R u6 Z651 6),Z3765,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u71 Z2003 71),Z2652⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2838,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3976,Z898,Z898⟩,Z1532,Z2253⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4050,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1658 1),Z2365⟩,⟨⟨Z542,Z3470,Z542,Z542⟩,⟨(R u57 Z1234 57),Z4135,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,Z2482⟩,⟨⟨(R u7 Z697 7),(R Z3905 u84 84),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,Z2061,Z2706⟩⟩,⟨⟨⟨(R Z188 u84 84),Z2887,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z945 u84 84),Z3996,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1563,(R u100 Z2269 100)⟩,⟨⟨Z434,Z3306,Z434,Z434⟩,⟨Z1105,Z4069,Z1105,Z1105⟩,(R u100 Z1730 100),Z2384⟩,⟨⟨Z579,Z3545,Z579,Z579⟩,⟨(R (R Z1295 u58 58) u154 154),Z4154,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1924 6),Z2542⟩,⟨⟨Z745,Z3923,Z745,Z745⟩,(R (R Z1454 u61 61) u157 157),Z2128,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2909,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u148 148),Z4012,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z469,Z3325,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1828 100),Z2412⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,(R u123 Z1355 123),(R u7 Z1965 7),Z2610⟩,⟨⟨Z787,Z3942,Z787,Z787⟩,Z1487,(R Z2169 u122 122),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3964,Z854,Z854⟩,Z1517,Z2229⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3083 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,(R Z4037 u84 84),Z1045,Z1045⟩,Z1636,Z2346⟩,⟨⟨Z521,Z3415,Z521,Z521⟩,⟨Z1204,Z4121,Z1204,Z1204⟩,Z1864,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,Z2019,Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2853 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,(R Z3982 u84 84),Z903,Z903⟩,Z1537,(R u100 Z2257 100)⟩,⟨⟨(R u1 Z382 1),Z3200,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4055,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨Z554,Z3491,Z554,Z554⟩,⟨Z1270,(R Z4140 u114 114),Z1270,Z1270⟩,(R Z1901 u69 69),Z2486⟩,⟨⟨(R u71 Z714 71),Z3909,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,(R u57 Z2074 57),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2892,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z4000,Z952,Z952⟩,Z1572,Z2283⟩,⟨⟨Z443,Z3310,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4073,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,(R u63 Z2388 63)⟩,⟨⟨Z592,Z3550,Z592,Z592⟩,⟨(R (R Z1318 u89 89) u122 122),Z4159,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2548⟩,⟨⟨Z755,Z3927,Z755,Z755⟩,Z1468,(R (R Z2138 u58 58) u170 170),Z2757⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2927 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1008,Z4018,Z1008,Z1008⟩,Z1616,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4093,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1837 100),Z2421⟩,⟨⟨(R Z628 u69 69),Z3665,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1369 u89 89),(R u7 Z1973 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),(R Z3946 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,Z2177,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3968,Z863,Z863⟩,Z1522,Z2236⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3088 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),(R (R Z4041 u84 84) u114 114),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2356⟩,⟨⟨Z527,Z3424,Z527,Z527⟩,⟨(R Z1215 u84 84),Z4126,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R Z1875 u5 5),Z2464⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,(R u100 Z2038 100),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3986,Z913,Z913⟩,(R u63 Z1543 63),Z2261⟩,⟨⟨(R u65 Z396 65),(R (R Z3207 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4059,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,Z2376⟩,⟨⟨Z567,Z3500,Z567,Z567⟩,⟨Z1275,Z4144,Z1275,Z1275⟩,(R u6 Z1909 6),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z723 71),Z3913,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u57 Z2081 57),Z2729⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2899,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z4004,Z962,Z962⟩,(R Z1585 u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z453,(R Z3314 u127 127),Z453,Z453⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1770 u36 36),(R u63 Z2394 63)⟩,⟨⟨(R Z601 u5 5),Z3582,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4165,Z1322,Z1322⟩,(R u70 Z1946 70),Z2560⟩,⟨⟨Z771,Z3931,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2143 u58 58) u170 170),Z2761⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u123 (R u121 Z3028 121) 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z4023,Z1019,Z1019⟩,Z1620,Z2332⟩,⟨⟨Z487,Z3373,Z487,Z487⟩,⟨Z1168,Z4097,Z1168,Z1168⟩,(R u100 Z1842 100),(R Z2433 u127 127)⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u71 Z1988 71),(R u123 Z2637 123)⟩,⟨⟨(R u1 Z806 1),Z3950,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R (R Z2193 u59 59) u171 171),Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2804 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2214⟩,⟨⟨(R u71 Z303 71),(R (R u123 Z3050 123) u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4028,Z1032,Z1032⟩,Z1625,Z2337⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,⟨Z1178,Z4114,Z1178,Z1178⟩,(R u100 Z1849 100),Z2439⟩,⟨⟨(R u6 Z647 6),Z3746,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1383,(R u71 Z1999 71),Z2648⟩⟩,⟨⟨⟨Z35,Z2833,Z35,Z35⟩,⟨(R (R Z895 u84 84) u114 114),Z3973,(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,Z1529,Z2250⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4046 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨Z534,Z3445,Z534,Z534⟩,⟨(R u57 Z1229 57),Z4132,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1884,Z2471⟩,⟨⟨Z686,Z3902,Z686,Z686⟩,Z1405,(R u100 Z2049 100),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z3993,Z935,Z935⟩,(R u63 Z1553 63),(R u100 Z2266 100)⟩,⟨⟨Z424,Z3303,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4066,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1720 100),Z2381⟩,⟨⟨Z576,Z3521,Z576,Z576⟩,⟨(R (R Z1292 u58 58) u154 154),(R Z4150 u114 114),(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u6 Z1920 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z732 71),Z3920,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),Z2122,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2906,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u148 148),Z4009,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2306⟩,⟨⟨Z463,Z3320,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1778 100),(R u63 Z2401 63)⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),Z1952,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,Z1484,(R (R Z2166 u105 105) u122 122),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2808 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3961,Z845,Z845⟩,Z1513,Z2224⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,(R Z4033 u84 84),Z1039,Z1039⟩,Z1630,Z2342⟩,⟨⟨Z510,Z3390,Z510,Z510⟩,⟨Z1191,Z4118,Z1191,Z1191⟩,Z1853,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z653 6),Z3773,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u71 Z2004 71),Z2654⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2839,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3979,Z899,Z899⟩,Z1533,(R u100 Z2254 100)⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4052,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1659 1),Z2366⟩,⟨⟨(R Z550 u140 140),Z3472,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 Z1235 57),Z4136,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,Z2483⟩,⟨⟨(R u7 Z700 7),(R Z3906 u84 84),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,(R u57 Z2067 57),Z2707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2888,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z947 u84 84),Z3997,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1565,Z2276⟩,⟨⟨Z437,Z3307,Z437,Z437⟩,⟨Z1110,(R Z4070 u114 114),Z1110,Z1110⟩,(R Z1744 u114 114),(R u63 Z2385 63)⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,⟨Z1307,Z4155,Z1307,Z1307⟩,(R u6 Z1925 6),Z2544⟩,⟨⟨Z746,Z3924,Z746,Z746⟩,Z1456,Z2130,Z2753⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2910,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u148 148),(R Z4015 u84 84),(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z472,Z3327,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1829 100),Z2413⟩,⟨⟨Z622,Z3651,Z622,Z622⟩,(R u123 Z1357 123),(R u7 Z1967 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z789,Z3943,Z789,Z789⟩,Z1488,Z2170,Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z2814 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,(R Z3965 u114 114),Z856,Z856⟩,Z1518,Z2230⟩,⟨⟨Z315,(R u123 Z3084 123),Z315,Z315⟩,⟨Z1048,(R Z4038 u84 84),Z1048,Z1048⟩,Z1637,Z2348⟩,⟨⟨Z522,Z3417,Z522,Z522⟩,⟨(R Z1210 u84 84),Z4123,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1866,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3823,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,Z2025,Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2854 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3983,Z905,Z905⟩,(R u63 Z1538 63),(R u100 Z2258 100)⟩,⟨⟨(R u1 Z383 1),Z3204,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1079 u150 150),(R Z4056 u114 114),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1679 65),Z2371⟩,⟨⟨Z561,Z3495,Z561,Z561⟩,⟨Z1271,Z4141,Z1271,Z1271⟩,(R Z1903 u69 69),Z2487⟩,⟨⟨(R u71 Z717 71),Z3910,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u84 84),(R u57 Z2076 57),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2896,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z953,(R Z4001 u114 114),Z953,Z953⟩,(R Z1582 u127 127),Z2285⟩,⟨⟨Z448,(R Z3311 u127 127),Z448,Z448⟩,⟨(R u7 Z1120 7),Z4074,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2389⟩,⟨⟨Z593,Z3551,Z593,Z593⟩,⟨(R (R Z1319 u89 89) u122 122),Z4160,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2551⟩,⟨⟨Z758,Z3928,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2140 u58 58) u170 170),Z2758⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u57 Z2928 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1009,Z4019,Z1009,Z1009⟩,Z1617,Z2329⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4094,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1838 100),(R Z2429 u127 127)⟩,⟨⟨(R Z630 u69 69),Z3666,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u7 Z1976 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3947,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,Z2179,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2820 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3969,Z866,Z866⟩,Z1523,Z2239⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3095,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4042 u84 84),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z528,Z3427,Z528,Z528⟩,⟨(R u57 Z1220 57),Z4127,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1876 u5 5),Z2465⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u100 Z2042 100),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2871,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3987,Z916,Z916⟩,(R u63 Z1544 63),Z2262⟩,⟨⟨(R u65 Z399 65),(R (R Z3209 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2377⟩,⟨⟨Z569,Z3501,Z569,Z569⟩,⟨Z1277,Z4145,Z1277,Z1277⟩,(R u6 Z1912 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z726 71),Z3914,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1433,(R u57 Z2083 57),Z2730⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2900,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4005,Z963,Z963⟩,(R Z1586 u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z454,(R Z3315 u127 127),Z454,Z454⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1773 100),Z2395⟩,⟨⟨(R Z602 u5 5),Z3602,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u70 Z1947 70),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z772,Z3932,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),Z2154,Z2762⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u123 (R u121 Z3029 121) 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z4024,Z1022,Z1022⟩,Z1621,Z2333⟩,⟨⟨Z490,Z3375,Z490,Z490⟩,⟨Z1170,Z4098,Z1170,Z1170⟩,(R u100 Z1844 100),(R Z2434 u127 127)⟩,⟨⟨(R u6 Z638 6),Z3691,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u71 Z1991 71),Z2639⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,(R (R Z2194 u59 59) u171 171),Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2805 u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,(R u123 Z2215 123)⟩,⟨⟨(R u71 Z308 71),Z3052,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4029,Z1034,Z1034⟩,Z1627,Z2339⟩,⟨⟨Z503,Z3384,Z503,Z503⟩,⟨Z1181,Z4115,Z1181,Z1181⟩,(R u100 Z1850 100),Z2444⟩,⟨⟨(R u6 Z648 6),Z3749,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R u71 Z2000 71),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2835,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z896 u114 114),Z3974,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1530,(R u100 Z2251 100)⟩,⟨⟨Z368,Z3178,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4048,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨Z537,Z3446,Z537,Z537⟩,⟨(R u57 Z1231 57),(R Z4133 u114 114),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1886,Z2473⟩,⟨⟨(R u7 Z688 7),Z3903,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1407,Z2051,Z2703⟩⟩,⟨⟨⟨Z141,(R (R Z2885 u64 64) u184 184),Z141,Z141⟩,⟨Z937,Z3994,Z937,Z937⟩,Z1561,(R u100 Z2267 100)⟩,⟨⟨Z431,Z3304,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4067,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1721 100),Z2382⟩,⟨⟨Z577,Z3522,Z577,Z577⟩,⟨(R (R Z1293 u58 58) u154 154),(R Z4151 u114 114),(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1921 6),(R u57 Z2506 57)⟩,⟨⟨Z735,Z3921,Z735,Z735⟩,(R (R Z1452 u61 61) u157 157),Z2124,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2907,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u148 148),Z4010,(R Z974 u148 148),(R Z974 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2311⟩,⟨⟨Z466,Z3321,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1780 100),Z2409⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,(R (R Z1348 u59 59) u155 155),Z1958,Z2594⟩,⟨⟨Z784,Z3939,Z784,Z784⟩,Z1485,(R (R Z2167 u105 105) u122 122),Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2811 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3962,Z847,Z847⟩,Z1514,Z2226⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,(R Z4034 u84 84),Z1041,Z1041⟩,Z1634,Z2343⟩,⟨⟨Z512,Z3412,Z512,Z512⟩,⟨Z1193,Z4119,Z1193,Z1193⟩,Z1860,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u70 Z661 70),Z3800,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,Z2005,Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2844,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3980,Z900,Z900⟩,Z1534,Z2255⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4053,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1661 u161 161),Z2367⟩,⟨⟨(R Z551 u140 140),Z3473,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1237,Z4137,Z1237,Z1237⟩,Z1895,Z2484⟩,⟨⟨(R u7 Z701 7),Z3907,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R u57 Z2070 57),Z2710⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2889,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z948 u84 84),Z3998,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1566,Z2280⟩,⟨⟨Z440,Z3308,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4071,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2386⟩,⟨⟨Z584,Z3547,Z584,Z584⟩,⟨Z1312,Z4156,Z1312,Z1312⟩,(R Z1926 u166 166),Z2545⟩,⟨⟨Z749,(R Z3925 u114 114),Z749,Z749⟩,Z1457,Z2132,Z2754⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2911,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,Z1614,(R Z2326 u125 125)⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4091,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1832 100),Z2415⟩,⟨⟨Z625,Z3661,Z625,Z625⟩,(R u123 Z1366 123),(R u7 Z1968 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z791,Z3944,Z791,Z791⟩,Z1490,Z2172,Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z2815 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,(R Z3966 u114 114),Z858,Z858⟩,Z1519,Z2233⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u123 Z3085 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4039 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,Z2351⟩,⟨⟨Z525,Z3418,Z525,Z525⟩,⟨(R Z1212 u84 84),Z4124,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1869,Z2462⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,(R Z2033 u36 36),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2857 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3984,Z907,Z907⟩,Z1540,Z2259⟩,⟨⟨(R u1 Z385 1),(R (R Z3205 u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1687 u105 105) u113 113),Z2372⟩,⟨⟨Z564,Z3496,Z564,Z564⟩,⟨Z1272,Z4142,Z1272,Z1272⟩,(R Z1904 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u84 84),(R u57 Z2078 57),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2897,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z955,(R Z4002 u114 114),Z955,Z955⟩,(R Z1583 u127 127),Z2294⟩,⟨⟨Z450,(R Z3312 u127 127),Z450,Z450⟩,⟨(R u7 Z1122 7),Z4075,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1768 u36 36),(R u63 Z2390 63)⟩,⟨⟨Z596,Z3557,Z596,Z596⟩,⟨(R (R Z1320 u89 89) u122 122),Z4162,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2553⟩,⟨⟨Z760,Z3929,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2141 u58 58) u170 170),Z2759⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z4021,Z1013,Z1013⟩,Z1618,Z2330⟩,⟨⟨Z481,Z3357,Z481,Z481⟩,⟨Z1158,(R Z4095 u114 114),Z1158,Z1158⟩,(R u100 Z1839 100),(R Z2431 u127 127)⟩,⟨⟨(R Z631 u69 69),Z3670,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1376,(R u7 Z1977 7),(R u123 Z2625 123)⟩,⟨⟨(R u1 Z802 1),Z3948,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2185,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2821 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3970,Z868,Z868⟩,Z1525,Z2242⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3096,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4043 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z529,Z3428,Z529,Z529⟩,⟨(R u57 Z1223 57),Z4128,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2467⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1398,(R u100 Z2043 100),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3988,Z919,Z919⟩,(R u63 Z1547 63),(R u100 Z2263 100)⟩,⟨⟨(R u65 Z405 65),(R Z3210 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,Z2378⟩,⟨⟨Z570,Z3505,Z570,Z570⟩,⟨Z1280,(R Z4147 u114 114),Z1280,Z1280⟩,(R u6 Z1914 6),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z727 71),Z3917,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,Z2117,Z2736⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2901,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z4006,Z964,Z964⟩,Z1587,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z457,Z3317,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1774 100),(R u63 Z2396 63)⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1949 70),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z775,Z3933,Z775,Z775⟩,Z1481,Z2161,Z2764⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 (R u121 Z3039 121) 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),(R Z4025 u114 114),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1622,Z2334⟩,⟨⟨Z493,Z3376,Z493,Z493⟩,⟨Z1172,Z4099,Z1172,Z1172⟩,(R u100 Z1846 100),Z2435⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1380,(R u71 Z1993 71),(R u123 Z2640 123)⟩,⟨⟨(R u1 Z809 1),Z3952,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,(R (R Z2195 u59 59) u171 171),(R Z2800 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,(R Z2218 u105 105)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,Z1628,Z2340⟩,⟨⟨Z504,Z3385,Z504,Z504⟩,⟨Z1184,(R Z4116 u114 114),Z1184,Z1184⟩,(R u100 Z1851 100),Z2446⟩,⟨⟨(R u6 Z650 6),Z3756,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u71 Z2002 71),Z2651⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2836,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z897 u84 84) u114 114),Z3975,(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,Z1531,Z2252⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨Z540,Z3469,Z540,Z540⟩,⟨(R u57 Z1232 57),Z4134,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1889,Z2476⟩,⟨⟨(R u7 Z691 7),Z3904,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,(R u100 Z2054 100),Z2704⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2886,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z939,Z3995,Z939,Z939⟩,Z1562,Z2268⟩,⟨⟨Z433,Z3305,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4068,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,Z2383⟩,⟨⟨Z578,Z3524,Z578,Z578⟩,⟨(R (R Z1294 u58 58) u154 154),Z4153,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u6 Z1923 6),Z2511⟩,⟨⟨Z739,Z3922,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),Z2126,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2908,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u148 148),Z4011,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2317⟩,⟨⟨Z468,Z3323,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2410⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,Z1354,(R u7 Z1962 7),Z2604⟩,⟨⟨Z786,Z3941,Z786,Z786⟩,Z1486,(R (R Z2168 u105 105) u122 122),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2812,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3963,Z849,Z849⟩,Z1516,Z2227⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,(R Z4035 u84 84),Z1043,Z1043⟩,Z1635,Z2345⟩,⟨⟨Z516,Z3413,Z516,Z516⟩,⟨Z1198,Z4120,Z1198,Z1198⟩,Z1863,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,Z2011,Z2658⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2845,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,(R Z3981 u84 84),Z902,Z902⟩,Z1535,Z2256⟩,⟨⟨(R u1 Z379 1),Z3198,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4054,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨(R Z553 u140 140),Z3488,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,(R Z1900 u69 69),Z2485⟩,⟨⟨(R Z709 u143 143),Z3908,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1417,(R u57 Z2072 57),Z2719⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2890,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z949 u84 84),Z3999,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1571,Z2281⟩,⟨⟨Z442,Z3309,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4072,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1758,Z2387⟩,⟨⟨Z590,Z3548,Z590,Z590⟩,⟨(R (R Z1317 u89 89) u122 122),Z4158,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2547⟩,⟨⟨Z752,(R Z3926 u114 114),Z752,Z752⟩,Z1462,Z2135,Z2755⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2926 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1006,Z4017,Z1006,Z1006⟩,Z1615,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1836 100),Z2419⟩,⟨⟨(R Z627 u69 69),Z3663,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 Z1367 123),(R u7 Z1971 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z792,(R Z3945 u84 84),Z792,Z792⟩,Z1491,Z2174,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2817 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3967,Z860,Z860⟩,Z1520,Z2235⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u123 Z3087 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4040 u84 84),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,Z2354⟩,⟨⟨Z526,Z3420,Z526,Z526⟩,⟨(R Z1214 u84 84),(R Z4125 u114 114),(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R Z1874 u5 5),Z2463⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,(R Z2034 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2858 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z3985,Z911,Z911⟩,(R u63 Z1541 63),(R u100 Z2260 100)⟩,⟨⟨(R u1 Z386 1),(R (R Z3206 u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4058,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2374⟩,⟨⟨Z566,Z3498,Z566,Z566⟩,⟨Z1274,Z4143,Z1274,Z1274⟩,Z1905,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u84 84),(R u57 Z2080 57),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2898,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z956,Z4003,Z956,Z956⟩,(R Z1584 u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z451,(R Z3313 u127 127),Z451,Z451⟩,⟨(R u7 Z1124 7),Z4077,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1769 u36 36),(R u63 Z2392 63)⟩,⟨⟨Z599,Z3559,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4163,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2554⟩,⟨⟨Z761,Z3930,Z761,Z761⟩,(R Z1478 u125 125),(R (R Z2142 u58 58) u170 170),Z2760⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 (R u121 Z3027 121) 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1017,Z4022,Z1017,Z1017⟩,Z1619,Z2331⟩,⟨⟨Z484,Z3372,Z484,Z484⟩,⟨Z1163,Z4096,Z1163,Z1163⟩,(R u100 Z1841 100),(R Z2432 u127 127)⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,Z1377,(R Z1979 u167 167),(R u123 Z2629 123)⟩,⟨⟨(R u1 Z804 1),Z3949,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R (R Z2191 u59 59) u171 171),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z2823 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3971,Z876,Z876⟩,Z1526,(R Z2247 u36 36)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3097,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,(R Z4044 u84 84),Z1057,Z1057⟩,(R u1 Z1649 1),Z2359⟩,⟨⟨Z530,Z3441,Z530,Z530⟩,⟨(R u57 Z1225 57),Z4129,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2468⟩,⟨⟨(R u70 Z679 70),Z3900,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1402,Z2045,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3989,Z921,Z921⟩,(R u63 Z1549 63),(R u100 Z2264 100)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3301,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4063,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1715 u36 36),Z2379⟩,⟨⟨Z574,Z3517,Z574,Z574⟩,⟨Z1283,(R Z4148 u114 114),Z1283,Z1283⟩,(R u6 Z1915 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3918,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1436,Z2119,Z2742⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2903,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z966,Z4007,Z966,Z966⟩,Z1599,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z459,Z3318,Z459,Z459⟩,⟨(R Z1132 u151 151),Z4082,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u100 Z1775 100),(R u63 Z2398 63)⟩,⟨⟨Z610,Z3632,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1950 70),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z777,Z3934,Z777,Z777⟩,Z1482,(R (R Z2164 u105 105) u122 122),Z2765⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 (R u121 Z3040 121) 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z4026,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1623,Z2335⟩,⟨⟨Z495,Z3378,Z495,Z495⟩,⟨Z1174,Z4100,Z1174,Z1174⟩,(R u100 Z1847 100),Z2436⟩,⟨⟨(R u6 Z642 6),Z3727,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,(R u71 Z1994 71),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z811 1),Z3953,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,(R (R Z2196 u59 59) u171 171),(R Z2801 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473764 ok2473764)
